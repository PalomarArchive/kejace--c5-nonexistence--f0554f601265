module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01CaseIIa

/-!
# Theorem N01 — Case (ii-b) Part 1: Algebraic PDE `(3.3)`, 4-Variable `H`, and Case (ii-b-1)

Assuming `caseII_rank0_reduction` (`F_b = 0`, `Λ*_b = 0`, `det2_D = 0`), this file:
1. Establishes reusable chain-rule helpers (`fracDeriv_aeval`, `fracDeriv_div_aeval`,
   `fracDeriv_tau_aeval`, `evalRatDeriv_ne_zero_of_algIndep`, `evalTauDeriv_mul_fracDeriv_of_linear`),
   `upperTau_eq_of_consistent`, and the max-power cancellation lemma
   `eq_zero_of_derivation_ratio_zero`.
2. Solves the algebraic PDE `det2_D = 0` via the maximal-power `(X 1 - X 2)^k` argument in
   `CharZero K` to prove `F3(s₁, w₀₁, Λ*) = F3(s₀, w₀₁, l₁)`, reduces `Λ*` to 4-variable
   `H(s₀, s₁, w₀₁, l₁) = RH / SH` (`deg_{s₁} ≤ 1`, `H|_{s₁=s₀} = l₁`), and proves the universal
   graph identity `A₁₅(u) * F3(u 1, u 10, u 12) + B₁₅(u) = 0` on `H* = {l₀ = H(s₀, s₁, w₀₁, l₁)}`.
3. Unconditionally closes **Case (ii-b-1)** (`F3_{s₀} = 0`): proves `H = l₁`, builds the 25-variable
   chart `HH` (`y234 = revRoot(X^(1)', z₂)`), proves the strictly lower-triangular `15×15` Jacobian
   of `(Ψ₄|_{l₁=l₂}, y012)` on `HH`, and contradicts `hg0 : normG Q x 0 ≠ 0` via `∂_{l₀}`!
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

open MvPolynomial Matrix Function
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap

variable {K : Type*} [Field K]

/-! ## Section 0: Chain Rule, Consistent-5 Transfer, and Max-Power Cancellation -/

section ChainRule

/-- Exact chain rule for `fracDeriv v (aeval u P)` on any polynomial `P : MvPolynomial (Fin m) K`. -/
theorem fracDeriv_aeval {m n : ℕ}
    (u : Fin m → FractionRing (MvPolynomial (Fin n) K)) (v : Fin n) (P : MvPolynomial (Fin m) K) :
    fracDeriv v (aeval u P) = ∑ i : Fin m, aeval u (pderiv i P) * fracDeriv v (u i) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : aeval u (C c : MvPolynomial (Fin m) K) =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (C c) := by
      rw [aeval_C, ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) _]
    rw [hc, fracDeriv_algebraMap, pderiv_C, map_zero]
    simp
  | add P Q hP hQ =>
    simp only [map_add, fracDeriv_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X, fracDeriv_mul, hP, pderiv_mul, pderiv_X, map_add, map_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    have hsingle : (∑ i : Fin m, aeval u P * aeval u ((Pi.single j (1 : MvPolynomial (Fin m) K) : Fin m → MvPolynomial (Fin m) K) i) *
        fracDeriv v (u i)) = aeval u P * fracDeriv v (u j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hswap : ∀ i : Fin m, ((Pi.single i (1 : MvPolynomial (Fin m) K) : Fin m → MvPolynomial (Fin m) K) j) =
        (Pi.single j (1 : MvPolynomial (Fin m) K) : Fin m → MvPolynomial (Fin m) K) i := fun i ↦ by
      by_cases h : i = j
      · subst h; rfl
      · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne h]
    simp_rw [hswap]
    rw [hsingle]
    have hcomm : (∑ i : Fin m, aeval u (pderiv i P) * fracDeriv v (u i) * u j) =
        ∑ i : Fin m, aeval u (pderiv i P) * u j * fracDeriv v (u i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomm]; ring

/-- Quotient rule for `fracDeriv v (a / b)` on arbitrary elements of `FractionRing (MvPolynomial (Fin n) K)`. -/
theorem fracDeriv_div_field {n : ℕ} (v : Fin n)
    (a b : FractionRing (MvPolynomial (Fin n) K)) (hb : b ≠ 0) :
    fracDeriv v (a / b) = (fracDeriv v a * b - a * fracDeriv v b) / b ^ 2 := by
  have hmul : (a / b) * b = a := div_mul_cancel₀ a hb
  have hd := congrArg (fracDeriv v) hmul
  rw [fracDeriv_mul] at hd
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  have h1 : fracDeriv v (a / b) * b ^ 2 = (fracDeriv v (a / b) * b) * b := by ring
  rw [h1]
  have h2 : fracDeriv v (a / b) * b = fracDeriv v a - (a / b) * fracDeriv v b := by
    linear_combination hd
  rw [h2, sub_mul, mul_assoc, div_mul_comm, mul_div_cancel_right₀ _ hb]
  ring

/-- Evaluate a 4-variable rational function `RH / SH` at `(a, b, w, l)` in any field `E` over `K`. -/
def evalH {E : Type*} [Field E] [Algebra K E] (RH SH : MvPolynomial (Fin 4) K)
    (a b w l : E) : E :=
  aeval ![a, b, w, l] RH / aeval ![a, b, w, l] SH

/-- The 4-variable rational function `RH / SH` inside `FractionRing (MvPolynomial (Fin 4) K)`. -/
def hFrac (RH SH : MvPolynomial (Fin 4) K) : FractionRing (MvPolynomial (Fin 4) K) :=
  algebraMap (MvPolynomial (Fin 4) K) _ RH / algebraMap (MvPolynomial (Fin 4) K) _ SH

/-- Quotient-rule partial derivative numerator of `R / S` in slot `i`. -/
def polyDerivNum {m : ℕ} (R S : MvPolynomial (Fin m) K) (i : Fin m) : MvPolynomial (Fin m) K :=
  pderiv i R * S - R * pderiv i S

/-- Evaluated partial derivative of a rational function `R / S` at `u : Fin m → E`. -/
def evalRatDeriv {m : ℕ} {E : Type*} [Field E] [Algebra K E]
    (R S : MvPolynomial (Fin m) K) (i : Fin m) (u : Fin m → E) : E :=
  aeval u (polyDerivNum R S i) / (aeval u S) ^ 2

/-- Chain rule for `fracDeriv v (aeval u R / aeval u S)`. -/
theorem fracDeriv_div_aeval {m n : ℕ}
    (R S : MvPolynomial (Fin m) K) (u : Fin m → FractionRing (MvPolynomial (Fin n) K))
    (hS : aeval u S ≠ 0) (v : Fin n) :
    fracDeriv v (aeval u R / aeval u S) =
      ∑ i : Fin m, evalRatDeriv R S i u * fracDeriv v (u i) := by
  rw [fracDeriv_div_field v _ _ hS, fracDeriv_aeval, fracDeriv_aeval, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [evalRatDeriv, polyDerivNum, map_sub, map_mul]
  field_simp [hS]

/-- Partial derivative of `tau = -B₁₅ / A₁₅` in slot `r : Fin 15` evaluated at `u : Fin 15 → E`. -/
def evalTauDeriv {E : Type*} [Field E] [Algebra K E]
    (Q : MvPolynomial (Vertex 4) K) (r : Fin 15) (u : Fin 15 → E) : E :=
  evalRatDeriv (-n01B15 Q) (n01A15 Q) r u

/-- Chain rule for `fracDeriv v (-aeval u (n01B15 Q) / aeval u (n01A15 Q))`. -/
theorem fracDeriv_tau_aeval {n : ℕ} (Q : MvPolynomial (Vertex 4) K)
    (u : Fin 15 → FractionRing (MvPolynomial (Fin n) K))
    (hA : aeval u (n01A15 Q) ≠ 0) (v : Fin n) :
    fracDeriv v (-aeval u (n01B15 Q) / aeval u (n01A15 Q)) =
      ∑ r : Fin 15, evalTauDeriv Q r u * fracDeriv v (u r) := by
  have h1 := fracDeriv_div_aeval (-n01B15 Q) (n01A15 Q) u hA v
  simpa only [map_neg, evalTauDeriv] using h1

/-- If `u : Fin m → K(n)` is algebraically independent over `K`, `evalRatDeriv R S i u ≠ 0` whenever
`fracDeriv i (R / S) ≠ 0`. -/
theorem evalRatDeriv_ne_zero_of_algIndep {m n : ℕ}
    {R S : MvPolynomial (Fin m) K} (hS : S ≠ 0)
    (u : Fin m → FractionRing (MvPolynomial (Fin n) K))
    (hu : ∀ F : MvPolynomial (Fin m) K, aeval u F = 0 → F = 0) (i : Fin m)
    (hfd : fracDeriv i
      (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) R /
       algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) S) ≠ 0) :
    evalRatDeriv R S i u ≠ 0 := by
  have hmS : algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) S ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS)
  have hnum_ne : polyDerivNum R S i ≠ 0 := by
    intro h0
    apply hfd
    rw [fracDeriv_div_field i _ _ hmS, fracDeriv_algebraMap, fracDeriv_algebraMap, ← map_mul, ← map_mul,
      ← map_sub]
    change algebraMap _ _ (polyDerivNum R S i) / _ = 0
    rw [h0, map_zero, zero_div]
  have hSu : aeval u S ≠ 0 := fun h0 ↦ hS (hu S h0)
  have hNu : aeval u (polyDerivNum R S i) ≠ 0 := fun h0 ↦ hnum_ne (hu _ h0)
  exact div_ne_zero hNu (pow_ne_zero 2 hSu)

/-- Implicit differentiation of `A₁₅(u) * t + B₁₅(u) = 0`. -/
theorem evalTauDeriv_mul_fracDeriv_of_linear {n : ℕ} (Q : MvPolynomial (Vertex 4) K)
    (u : Fin 15 → FractionRing (MvPolynomial (Fin n) K))
    (t : FractionRing (MvPolynomial (Fin n) K))
    (hA : aeval u (n01A15 Q) ≠ 0)
    (hlin : aeval u (n01A15 Q) * t + aeval u (n01B15 Q) = 0) (v : Fin n) :
    ∑ r : Fin 15, evalTauDeriv Q r u * fracDeriv v (u r) = fracDeriv v t := by
  have ht : -aeval u (n01B15 Q) / aeval u (n01A15 Q) = t := by
    rw [div_eq_iff hA]; linear_combination -hlin
  rw [← fracDeriv_tau_aeval Q u hA v, ht]

/-- **Consistent-5 transfer between any two upper faces `f₁, f₂`** whenever all 5 lower `A₁₅`
and both upper `A₁₅` are nonzero. -/
theorem upperTau_eq_of_consistent [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {E : Type*} [Field E] [Algebra K E] (y : Fin 26 → E) (f₁ f₂ : Fin 5)
    (hA_low : ∀ m : Fin 5, initPull (K := K) y (lowerA4 (polyFn Q) m) ≠ 0)
    (hA_up1 : aeval (upperFaceCoord (K := K) Q y f₁) (n01A15 Q) ≠ 0)
    (hA_up2 : aeval (upperFaceCoord (K := K) Q y f₂) (n01A15 Q) ≠ 0) :
    (-aeval (upperFaceCoord (K := K) Q y f₁) (n01B15 Q)) /
      aeval (upperFaceCoord (K := K) Q y f₁) (n01A15 Q) =
    (-aeval (upperFaceCoord (K := K) Q y f₂) (n01B15 Q)) /
      aeval (upperFaceCoord (K := K) Q y f₂) (n01A15 Q) := by
  have hcross : hatA Q f₁ * hatB Q f₂ = hatA Q f₂ * hatB Q f₁ := by
    rw [hfacA f₁, hfacB f₂, hfacA f₂, hfacB f₁]; ring
  have hpull := congrArg (initPull (K := K) y) hcross
  rw [map_mul, map_mul] at hpull
  obtain ⟨hA1, hB1⟩ := initPull_upper_clearing hMA y f₁ (fun m _ ↦ hA_low m)
  obtain ⟨hA2, hB2⟩ := initPull_upper_clearing hMA y f₂ (fun m _ ↦ hA_low m)
  rw [hA1, hB2, hA2, hB1] at hpull
  have hprod1 : (∏ m ∈ Finset.univ.erase f₁, initPull (K := K) y (lowerA4 (polyFn Q) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_low m
  have hprod2 : (∏ m ∈ Finset.univ.erase f₂, initPull (K := K) y (lowerA4 (polyFn Q) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_low m
  have hmul : (∏ m ∈ Finset.univ.erase f₁, initPull (K := K) y (lowerA4 (polyFn Q) m)) *
      (∏ m ∈ Finset.univ.erase f₂, initPull (K := K) y (lowerA4 (polyFn Q) m)) ≠ 0 :=
    mul_ne_zero hprod1 hprod2
  have heq : aeval (upperFaceCoord (K := K) Q y f₁) (n01A15 Q) *
      aeval (upperFaceCoord (K := K) Q y f₂) (n01B15 Q) =
      aeval (upperFaceCoord (K := K) Q y f₂) (n01A15 Q) *
      aeval (upperFaceCoord (K := K) Q y f₁) (n01B15 Q) :=
    mul_left_cancel₀ hmul (by linear_combination hpull)
  rw [div_eq_div_iff hA_up1 hA_up2]
  linear_combination heq

/-- If `rename (update id b a) P = 0` (with `a ≠ b`), then `(X a - X b) ∣ P`. -/
theorem sub_X_dvd_of_rename_update_eq_zero {n : ℕ} {a b : Fin n} (_hab : a ≠ b)
    (P : MvPolynomial (Fin n) K) (hP : rename (update (id : Fin n → Fin n) b a) P = 0) :
    (X a - X b : MvPolynomial (Fin n) K) ∣ P := by
  let toPoly : MvPolynomial (Fin n) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
    aeval (fun j : Fin n ↦ if j = b then Polynomial.X else Polynomial.C (X j))
  let fromPoly : Polynomial (MvPolynomial (Fin n) K) →ₐ[K] MvPolynomial (Fin n) K :=
    (Polynomial.aeval (X b : MvPolynomial (Fin n) K)).restrictScalars K
  have hcomp_id : fromPoly.comp toPoly = AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext; intro j
    by_cases hj : j = b
    · subst hj; simp [toPoly, fromPoly]
    · simp [toPoly, fromPoly, hj]
  have hroot : Polynomial.IsRoot (toPoly P) (X a) := by
    rw [Polynomial.IsRoot.def]
    have hev : ((Polynomial.aeval (X a : MvPolynomial (Fin n) K)).restrictScalars K).comp toPoly =
        rename (update (id : Fin n → Fin n) b a) := by
      apply MvPolynomial.algHom_ext; intro j
      by_cases hj : j = b
      · subst hj; simp [toPoly, update_self]
      · simp [toPoly, hj]
    have h1 := congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K ↦ f P) hev
    simpa [Polynomial.aeval_def, hP] using h1
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-fromPoly Q, ?_⟩
  have hback := congrArg fromPoly hQ
  have hid : fromPoly (toPoly P) = P :=
    congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K ↦ f P) hcomp_id
  rw [hid, map_mul, map_sub] at hback
  simp only [fromPoly, AlgHom.coe_restrictScalars', Polynomial.aeval_X, Polynomial.aeval_C] at hback
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hback
  change P = (X a - X b) * -((Polynomial.aeval (X b)) Q)
  rw [hback]; ring

/-- Extracting the maximal power of `(X a - X b)` dividing a nonzero polynomial `P`. -/
theorem exists_max_pow_sub_dvd {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (P : MvPolynomial (Fin n) K) (hP : P ≠ 0) :
    ∃ (k : ℕ) (U : MvPolynomial (Fin n) K),
      P = (X a - X b) ^ k * U ∧ rename (update (id : Fin n → Fin n) b a) U ≠ 0 := by
  suffices ∀ d : ℕ, ∀ P : MvPolynomial (Fin n) K, P ≠ 0 → P.degreeOf b ≤ d →
      ∃ (k : ℕ) (U : MvPolynomial (Fin n) K),
        P = (X a - X b) ^ k * U ∧ rename (update (id : Fin n → Fin n) b a) U ≠ 0 from
    this (P.degreeOf b) P hP le_rfl
  intro d
  induction d with
  | zero =>
    intro P hP hd
    refine ⟨0, P, by simp, fun h0 ↦ hP ?_⟩
    have hfix : rename (update (id : Fin n → Fin n) b a) P = P := by
      have hb0 : P.degreeOf b = 0 := Nat.le_zero.mp hd
      have hnv : b ∉ P.vars := by rwa [mem_vars_iff_degreeOf_ne_zero, not_not]
      rw [rename_eq_aeval]
      conv_rhs => rw [← aeval_X_left_apply P]
      exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K (MvPolynomial (Fin n) K)) hb0 fun j hj ↦ by
        simp [Function.update_of_ne hj]
    exact hfix ▸ h0
  | succ d ih =>
    intro P hP hd
    by_cases hr : rename (update (id : Fin n → Fin n) b a) P = 0
    · obtain ⟨Q, hQ⟩ := sub_X_dvd_of_rename_update_eq_zero hab P hr
      have hQ0 : Q ≠ 0 := fun h ↦ hP (by rw [hQ, h, mul_zero])
      have hdegQ : Q.degreeOf b ≤ d := by
        let eOpt : Fin n ≃ Option {j : Fin n // j ≠ b} := (Equiv.optionSubtypeNe b).symm
        let f_b : MvPolynomial (Fin n) K ≃ₐ[K] Polynomial (MvPolynomial {j : Fin n // j ≠ b} K) :=
          (renameEquiv K eOpt).trans (optionEquivLeft K {j : Fin n // j ≠ b})
        have heOpt_b : eOpt b = none := Equiv.symm_apply_eq _ |>.mpr rfl
        have heOpt_a : eOpt a = some ⟨a, hab⟩ := Equiv.symm_apply_eq _ |>.mpr rfl
        have hdeg_eq (R : MvPolynomial (Fin n) K) : R.degreeOf b = (f_b R).natDegree := by
          have hren_deg : (rename eOpt R).degreeOf none = R.degreeOf b := by
            rw [← heOpt_b, degreeOf_eq_sup, degreeOf_eq_sup,
              MvPolynomial.support_rename_of_injective eOpt.injective, Finset.sup_image]
            exact Finset.sup_congr rfl fun d _ ↦ Finsupp.mapDomain_apply_of_injective eOpt.injective d b
          rw [← hren_deg]
          exact (MvPolynomial.natDegree_optionEquivLeft (p := rename eOpt R)).symm
        have hlt : Q.degreeOf b < P.degreeOf b := by
          rw [hdeg_eq Q, hdeg_eq P, hQ, map_mul]
          have hfb_sub : f_b (X a - X b) = Polynomial.C (X ⟨a, hab⟩) - Polynomial.X := by
            simp only [f_b, AlgEquiv.trans_apply, map_sub, renameEquiv_apply, rename_X,
              heOpt_a, heOpt_b, optionEquivLeft_X_some, optionEquivLeft_X_none]
          have hmon : (Polynomial.C (X ⟨a, hab⟩ : MvPolynomial {j : Fin n // j ≠ b} K) - Polynomial.X).leadingCoeff = -1 := by
            rw [show Polynomial.C (X ⟨a, hab⟩ : MvPolynomial {j : Fin n // j ≠ b} K) - Polynomial.X =
              -(Polynomial.X - Polynomial.C (X ⟨a, hab⟩)) by ring]
            rw [Polynomial.leadingCoeff_neg, (Polynomial.monic_X_sub_C _).leadingCoeff]
          have hnat1 : (Polynomial.C (X ⟨a, hab⟩ : MvPolynomial {j : Fin n // j ≠ b} K) - Polynomial.X).natDegree = 1 := by
            rw [show Polynomial.C (X ⟨a, hab⟩ : MvPolynomial {j : Fin n // j ≠ b} K) - Polynomial.X =
              -(Polynomial.X - Polynomial.C (X ⟨a, hab⟩)) by ring]
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
          have hQ_ne : f_b Q ≠ 0 := fun h ↦ hQ0 (f_b.injective (h.trans (map_zero _).symm))
          have hsub_ne : f_b (X a - X b) ≠ 0 := by
            rw [hfb_sub]; intro h0
            have := congrArg Polynomial.leadingCoeff h0
            rw [hmon, Polynomial.leadingCoeff_zero] at this
            exact neg_ne_zero.mpr one_ne_zero this
          rw [Polynomial.natDegree_mul hsub_ne hQ_ne, hfb_sub, hnat1]; omega
        omega
      obtain ⟨k, U, hU, hUr⟩ := ih Q hQ0 hdegQ
      exact ⟨k + 1, U, by rw [hQ, hU, pow_succ']; ring, hUr⟩
    · exact ⟨0, P, by simp, hr⟩

/-- **Max-power cancellation lemma for a polynomial derivation `D = A * ∂_a - B * ∂_c`:**
if `D N * M = N * D M`, `B * ∂_c(X a - X b) = 0`, `rename (update id b a) N = 0`,
`rename (update id b a) M ≠ 0`, and `rename (update id b a) A ≠ 0`, then `N = 0`! -/
theorem eq_zero_of_derivation_ratio_zero [CharZero K] {n : ℕ}
    {a b c : Fin n} (hab : a ≠ b)
    (A B N M : MvPolynomial (Fin n) K)
    (hBsub : B * pderiv c (X a - X b : MvPolynomial (Fin n) K) = 0)
    (hA : rename (update (id : Fin n → Fin n) b a) A ≠ 0)
    (hM : rename (update (id : Fin n → Fin n) b a) M ≠ 0)
    (hN : rename (update (id : Fin n → Fin n) b a) N = 0)
    (hD : (A * pderiv a N - B * pderiv c N) * M = N * (A * pderiv a M - B * pderiv c M)) :
    N = 0 := by
  by_contra hN0
  obtain ⟨k, U, hNU, hUr⟩ := exists_max_pow_sub_dvd hab N hN0
  have hk0 : k ≠ 0 := by
    intro hk; subst hk; simp only [pow_zero, one_mul] at hNU
    exact hUr (hNU ▸ hN)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hpa : pderiv a ((X a - X b : MvPolynomial (Fin n) K) ^ (m + 1) * U) =
      ((m + 1 : ℕ) : MvPolynomial (Fin n) K) * (X a - X b) ^ m * U +
        (X a - X b) ^ (m + 1) * pderiv a U := by
    rw [pderiv_mul, pderiv_pow, map_sub, pderiv_X_self, pderiv_X, Pi.single_eq_of_ne hab.symm,
      sub_zero, mul_one]
    simp only [Nat.add_sub_cancel]
  have hpc : B * pderiv c ((X a - X b : MvPolynomial (Fin n) K) ^ (m + 1) * U) =
      B * ((X a - X b) ^ (m + 1) * pderiv c U) := by
    rw [pderiv_mul, pderiv_pow]
    simp only [Nat.add_sub_cancel]
    have h0 : B * (((m + 1 : ℕ) : MvPolynomial (Fin n) K) * (X a - X b) ^ m *
        pderiv c (X a - X b) * U) = 0 := by
      calc B * (((m + 1 : ℕ) : MvPolynomial (Fin n) K) * (X a - X b) ^ m *
            pderiv c (X a - X b) * U)
          = (B * pderiv c (X a - X b)) * (((m + 1 : ℕ) : MvPolynomial (Fin n) K) *
            (X a - X b) ^ m * U) := by ring
        _ = 0 := by rw [hBsub, zero_mul]
    rw [mul_add, h0, zero_add]
  rw [hNU, hpa, hpc] at hD
  have hsub_ne : (X a - X b : MvPolynomial (Fin n) K) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun j : Fin n ↦ if j = a then (1 : K) else 0)) h0
    simp [hab.symm] at hev
  have hpow_ne : (X a - X b : MvPolynomial (Fin n) K) ^ m ≠ 0 := pow_ne_zero m hsub_ne
  have hfac : (X a - X b) ^ m *
      (((m + 1 : ℕ) : MvPolynomial (Fin n) K) * A * U * M) =
      (X a - X b) ^ m *
      ((X a - X b) * (U * (A * pderiv a M - B * pderiv c M) -
        (A * pderiv a U - B * pderiv c U) * M)) := by
    rw [pow_succ'] at hD
    linear_combination hD
  have hcancel := mul_left_cancel₀ hpow_ne hfac
  have hren := congrArg (rename (update (id : Fin n → Fin n) b a)) hcancel
  have hsub_zero : rename (update (id : Fin n → Fin n) b a) (X a - X b : MvPolynomial (Fin n) K) = 0 := by
    simp [update_self, Function.update_of_ne hab]
  rw [map_mul, map_mul, map_mul, map_mul, hsub_zero, zero_mul, map_natCast] at hren
  have hm_ne : (((m + 1 : ℕ) : MvPolynomial (Fin n) K)) ≠ 0 := by
    rw [← map_natCast C]
    exact fun h0 ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) (C_injective _ _ (h0.trans (map_zero _).symm))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hA) hUr) hM hren

/-- Companion to `eq_zero_of_derivation_ratio_zero` when differentiating in `b` directly (`∂_b`). -/
theorem eq_zero_of_pderiv_ratio_zero [CharZero K] {n : ℕ}
    {a b : Fin n} (hab : a ≠ b)
    (N M : MvPolynomial (Fin n) K)
    (hM : rename (update (id : Fin n → Fin n) b a) M ≠ 0)
    (hN : rename (update (id : Fin n → Fin n) b a) N = 0)
    (hD : pderiv b N * M = N * pderiv b M) :
    N = 0 := by
  by_contra hN0
  obtain ⟨k, U, hNU, hUr⟩ := exists_max_pow_sub_dvd hab N hN0
  have hk0 : k ≠ 0 := by
    intro hk; subst hk; simp only [pow_zero, one_mul] at hNU
    exact hUr (hNU ▸ hN)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hpb : pderiv b ((X a - X b : MvPolynomial (Fin n) K) ^ (m + 1) * U) =
      -(((m + 1 : ℕ) : MvPolynomial (Fin n) K) * (X a - X b) ^ m * U) +
        (X a - X b) ^ (m + 1) * pderiv b U := by
    rw [pderiv_mul, pderiv_pow, map_sub, pderiv_X, Pi.single_eq_of_ne hab, pderiv_X_self]
    simp only [Nat.add_sub_cancel]; ring
  rw [hNU, hpb] at hD
  have hsub_ne : (X a - X b : MvPolynomial (Fin n) K) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun j : Fin n ↦ if j = a then (1 : K) else 0)) h0
    simp [hab.symm] at hev
  have hpow_ne : (X a - X b : MvPolynomial (Fin n) K) ^ m ≠ 0 := pow_ne_zero m hsub_ne
  have hfac : (X a - X b) ^ m *
      (((m + 1 : ℕ) : MvPolynomial (Fin n) K) * U * M) =
      (X a - X b) ^ m *
      ((X a - X b) * (pderiv b U * M - U * pderiv b M)) := by
    rw [pow_succ'] at hD
    linear_combination -hD
  have hcancel := mul_left_cancel₀ hpow_ne hfac
  have hren := congrArg (rename (update (id : Fin n → Fin n) b a)) hcancel
  have hsub_zero : rename (update (id : Fin n → Fin n) b a) (X a - X b : MvPolynomial (Fin n) K) = 0 := by
    simp [update_self, Function.update_of_ne hab]
  rw [map_mul, map_mul, map_mul, hsub_zero, zero_mul, map_natCast] at hren
  have hm_ne : (((m + 1 : ℕ) : MvPolynomial (Fin n) K)) ≠ 0 := by
    rw [← map_natCast C]
    exact fun h0 ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) (C_injective _ _ (h0.trans (map_zero _).symm))
  exact mul_ne_zero (mul_ne_zero hm_ne hUr) hM hren

end ChainRule

/-! ## Section 1: PDE `(3.3)` → 4-Variable `H` and Universal Graph Identity on `H*` -/

section PDEAndH4

/-- The 4 surviving slots of `H` inside `Fin 9`: `0=s₀ (1), 1=s₁ (2), 2=w₀₁ (5), 3=l₁ (6)`. -/
def surv4In9 : Fin 4 → Fin 9 := ![1, 2, 5, 6]

theorem surv4In9_injective : Function.Injective surv4In9 := by decide

def keep4In9 : Finset (Fin 9) := {1, 2, 5, 6}

def invSurv4In9 (j : Fin 9) : Option (Fin 4) :=
  match j.1 with
  | 1 => some 0
  | 2 => some 1
  | 5 => some 2
  | 6 => some 3
  | _ => none

theorem invSurv4In9_spec : ∀ j : Fin 9,
    (j ∈ keep4In9 ∧ ∃ i : Fin 4, invSurv4In9 j = some i ∧ surv4In9 i = j) ∨
    (j ∉ keep4In9 ∧ invSurv4In9 j = none) := by decide

/-- Embedding of the 4 arguments `(s₀, s₁, w₀₁, l₁)` of `H` inside `Fin 14` (`surv9Idx ∘ surv4In9`). -/
def surv4In14 : Fin 4 → Fin 14 := ![1, 2, 10, 11]

theorem surv9Idx_comp_surv4In9 : surv9Idx ∘ surv4In9 = surv4In14 := by
  funext i; fin_cases i <;> rfl

/-- **Universal polynomial identity on `H*`:** from `lamStarNum14 * SH = RH * lamStarDen14`,
ANY `u : Fin 15 → E` over ANY field `E / K` satisfying `u 11 = evalH RH SH (u 1) (u 2) (u 10) (u 12)`
satisfies `A₁₅(u) * F3(u 1, u 10, u 12) + B₁₅(u) = 0`! -/
theorem hstar_linear_eq {E : Type*} [Field E] [Algebra K E]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {RF3 SF3 : MvPolynomial (Fin 3) K} {RH SH : MvPolynomial (Fin 4) K}
    (hcross4_14 : lamStarNum14 Q RF3 SF3 * rename surv4In14 SH =
      rename surv4In14 RH * lamStarDen14 Q RF3 SF3)
    (u : Fin 15 → E)
    (hSH : aeval ![u 1, u 2, u 10, u 12] SH ≠ 0)
    (hSF3 : aeval ![u 1, u 10, u 12] SF3 ≠ 0)
    (hl0 : u 11 = evalH RH SH (u 1) (u 2) (u 10) (u 12)) :
    aeval u (n01A15 Q) * evalF3 RF3 SF3 (u 1) (u 10) (u 12) + aeval u (n01B15 Q) = 0 := by
  let u14 : Fin 14 → E := fun j ↦ u ((11 : Fin 15).succAbove j)
  have hu14_1 : u14 1 = u 1 := rfl
  have hu14_2 : u14 2 = u 2 := rfl
  have hu14_10 : u14 10 = u 10 := rfl
  have hu14_11 : u14 11 = u 12 := rfl
  have hSF3_14 : aeval ![u14 1, u14 10, u14 11] SF3 ≠ 0 := hSF3
  let u15 : Fin 15 → E := fun r ↦
    match invSkip11 r with | some i => u14 i | none => evalF3 RF3 SF3 (u14 1) (u14 10) (u14 11)
  have hnum : aeval u14 (lamStarNum14 Q RF3 SF3) =
      aeval ![u14 1, u14 10, u14 11] SF3 * aeval u15 (revRootNum Q 11) :=
    aeval_lamStarNum14 hMA RF3 SF3 u14 hSF3_14
  have hden : aeval u14 (lamStarDen14 Q RF3 SF3) =
      aeval ![u14 1, u14 10, u14 11] SF3 * aeval u15 (revRootDen Q 11) :=
    aeval_lamStarDen14 hMA RF3 SF3 u14 hSF3_14
  have hev := congrArg (aeval u14) hcross4_14
  rw [map_mul, map_mul, hnum, hden] at hev
  have hren (P : MvPolynomial (Fin 4) K) :
      aeval u14 (rename surv4In14 P) = aeval ![u 1, u 2, u 10, u 12] P := by
    rw [aeval_rename]
    have hfn : u14 ∘ surv4In14 = ![u 1, u 2, u 10, u 12] := by funext i; fin_cases i <;> rfl
    rw [hfn]
  rw [hren SH, hren RH] at hev
  have hrev_eq : aeval u15 (revRootNum Q 11) * aeval ![u 1, u 2, u 10, u 12] SH =
      aeval ![u 1, u 2, u 10, u 12] RH * aeval u15 (revRootDen Q 11) :=
    mul_left_cancel₀ hSF3_14 (by linear_combination hev)
  have hrev_u11 : u 11 * aeval u15 (revRootDen Q 11) - aeval u15 (revRootNum Q 11) = 0 := by
    rw [hl0, evalH]
    field_simp [hSH]
    linear_combination -hrev_eq
  -- Expand `revRootDen Q 11` and `revRootNum Q 11` using `eq_killVarBT_add_X_mul_pderiv`!
  have hlinA := congrArg (aeval u) (eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15))
    (n01A15_degreeOf_le_one hMA 11))
  have hlinB := congrArg (aeval u) (eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15))
    (n01B15_degreeOf_le_one hMA 11))
  rw [map_add, map_mul, aeval_X] at hlinA hlinB
  have hagree (G : MvPolynomial (Fin 15) K) (hG0 : G.degreeOf 11 = 0) :
      aeval u15 G = aeval u G := by
    refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K E) hG0 fun r hr ↦ ?_
    have hne11 : r.1 ≠ 11 := fun h ↦ hr (Fin.ext h)
    by_cases hlt : r.1 < 11
    · simp only [u15, invSkip11, hlt, ↓reduceDIte, u14]
      congr 1; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
    · simp only [u15, invSkip11, hlt, hne11, ↓reduceDIte, u14]
      congr 1; ext; simp only [Fin.succAbove, Fin.lt_def]
      have hnotlt : ¬ (r.1 - 1 < 11) := by omega
      simp [hnotlt]; omega
  have hu15_11 : u15 11 = evalF3 RF3 SF3 (u 1) (u 10) (u 12) := by
    simp [u15, invSkip11, hu14_1, hu14_10, hu14_11]
  have hrevD : aeval u15 (revRootDen Q 11) =
      evalF3 RF3 SF3 (u 1) (u 10) (u 12) * aeval u (pderiv 11 (n01A15 Q)) +
      aeval u (pderiv 11 (n01B15 Q)) := by
    rw [revRootDen, map_add, map_mul, aeval_X, hu15_11,
      hagree _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 11)),
      hagree _ (degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA 11))]
    ring
  have hrevN : aeval u15 (revRootNum Q 11) =
      -(evalF3 RF3 SF3 (u 1) (u 10) (u 12) * aeval u (killVarBT 11 (n01A15 Q)) +
        aeval u (killVarBT 11 (n01B15 Q))) := by
    rw [revRootNum, map_neg, map_add, map_mul, aeval_X, hu15_11,
      hagree _ (degreeOf_killVarBT_self 11 (n01A15 Q)),
      hagree _ (degreeOf_killVarBT_self 11 (n01B15 Q))]
    ring
  rw [hrevD, hrevN] at hrev_u11
  rw [hlinA, hlinB]
  linear_combination hrev_u11

/-- **PDE `(3.3)` reduction to 4-variable `H(s₀, s₁, w₀₁, l₁) = RH / SH`:**
from `det2_D = 0`, `deg_{s₁} ≤ 1`, and `Λ*|_{s₁=s₀} = l₁`, proves `F3(s₁, w₀₁, Λ*) = F3(s₀, w₀₁, l₁)`,
projects `(R9, S9)` to 4 variables `(RH, SH)` with `deg_{s₁} ≤ 1`, `H|_{s₁=s₀} = l₁`,
`lamStarNum14 * SH = RH * lamStarDen14`, and `F3(s₁, w₀₁, H) = F3(s₀, w₀₁, l₁)`! -/
theorem exists_H4_of_rank0 [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    {R9 S9 : MvPolynomial (Fin 9) K}
    (hS9_eval : eval (lam9Pt x) S9 ≠ 0)
    (hR9_eval : eval (lam9Pt x) R9 / eval (lam9Pt x) S9 = x 3)
    (hdegR : R9.degreeOf 2 ≤ 1) (hdegS : S9.degreeOf 2 ≤ 1)
    (hdiag9 : rename (update (id : Fin 9 → Fin 9) 2 1) R9 =
      X 6 * rename (update (id : Fin 9 → Fin 9) 2 1) S9)
    (hcross9 : lamStarNum14 Q RF3 SF3 * rename surv9Idx S9 =
      rename surv9Idx R9 * lamStarDen14 Q RF3 SF3)
    (hdet2 : det2_D R9 S9 RF3 SF3 = 0) :
    ∃ RH SH : MvPolynomial (Fin 4) K,
      eval ![x 1, x 1, x 2, x 3] SH ≠ 0 ∧
      eval ![x 1, x 1, x 2, x 3] RH / eval ![x 1, x 1, x 2, x 3] SH = x 3 ∧
      RH.degreeOf 1 ≤ 1 ∧ SH.degreeOf 1 ≤ 1 ∧
      rename (update (id : Fin 4 → Fin 4) 1 0) RH =
        X 3 * rename (update (id : Fin 4 → Fin 4) 1 0) SH ∧
      lamStarNum14 Q RF3 SF3 * rename surv4In14 SH =
        rename surv4In14 RH * lamStarDen14 Q RF3 SF3 ∧
      aeval ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] SF3 ≠ 0 ∧
      evalF3 RF3 SF3 (Xfrac (K := K) (1 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (hFrac RH SH) =
        evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4)) := by
  have hSF3_ne : SF3 ≠ 0 := fun h0 ↦ hSF3_eval (by rw [h0, map_zero])
  have hS9_ne : S9 ≠ 0 := fun h0 ↦ hS9_eval (by rw [h0, map_zero])
  -- Step 1: Build `G = F3(s₁, w₀₁, Λ*) - F3(s₀, w₀₁, l₁)` inside `LocalHom σPt` at `lam9Pt x`!
  let σPt : MvPolynomial (Fin 9) K →ₐ[K] K := aeval (lam9Pt x)
  have hS9_pt : σPt S9 ≠ 0 := hS9_eval
  let lamL : LocalHom σPt := mkLocal σPt R9 S9 hS9_pt
  have hlamL_toFrac : toFracHom σPt lamL = lam9Frac R9 S9 := toFracHom_mkLocal σPt R9 S9 hS9_pt
  have hlamL_spec : specHom σPt lamL = x 3 := by
    rw [specHom_mkLocal]; exact hR9_eval
  let argsL : Fin 3 → LocalHom σPt :=
    ![algebraMap (MvPolynomial (Fin 9) K) (LocalHom σPt) (X 2),
      algebraMap (MvPolynomial (Fin 9) K) (LocalHom σPt) (X 5), lamL]
  have hargsL_toFrac : (fun i ↦ toFracHom σPt (argsL i)) =
      ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] := by
    funext i; fin_cases i <;> simp [argsL, hlamL_toFrac, Xfrac]
  have hargsL_spec : (fun i ↦ specHom σPt (argsL i)) = ![x 1, x 2, x 3] := by
    funext i; fin_cases i
    · change specHom σPt (algebraMap (MvPolynomial (Fin 9) K) (LocalHom σPt) (X 2)) = x 1
      rw [specHom_algebraMap]; simp [σPt, lam9Pt]
    · change specHom σPt (algebraMap (MvPolynomial (Fin 9) K) (LocalHom σPt) (X 5)) = x 2
      rw [specHom_algebraMap]; simp [σPt, lam9Pt]
    · exact hlamL_spec
  have hSF3_argsL : specHom σPt (aeval argsL SF3) ≠ 0 := by
    rw [← AlgHom.comp_apply, comp_aeval]
    change eval (fun i ↦ specHom σPt (argsL i)) SF3 ≠ 0
    rw [hargsL_spec]; exact hSF3_eval
  have hSF3_f3In9 : σPt (rename f3In9 SF3) ≠ 0 := by
    change eval (lam9Pt x) (rename f3In9 SF3) ≠ 0
    rw [eval_rename, show lam9Pt x ∘ f3In9 = ![x 1, x 2, x 3] by funext i; fin_cases i <;> rfl]
    exact hSF3_eval
  let G_loc : LocalHom σPt :=
    divLocal σPt (aeval argsL RF3) (aeval argsL SF3) hSF3_argsL -
    mkLocal σPt (rename f3In9 RF3) (rename f3In9 SF3) hSF3_f3In9
  have hGL_toFrac : toFracHom σPt G_loc =
      evalF3 RF3 SF3 (Xfrac (K := K) (2 : Fin 9)) (Xfrac (K := K) (5 : Fin 9)) (lam9Frac R9 S9) -
      f3_9Frac RF3 SF3 := by
    simp only [G_loc, map_sub, toFracHom_divLocal, toFracHom_mkLocal, evalF3, f3_9Frac]
    congr 1
    have ha (P : MvPolynomial (Fin 3) K) :
        toFracHom σPt (aeval argsL P) =
          aeval ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun f ↦ aeval (R := K) f P) hargsL_toFrac
    rw [ha RF3, ha SF3]
  have hSF3_lam9_ne : aeval ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] SF3 ≠ 0 := by
    have ha : toFracHom σPt (aeval argsL SF3) =
        aeval ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] SF3 := by
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun f ↦ aeval (R := K) f SF3) hargsL_toFrac
    rw [← ha]
    exact toFracHom_ne_zero_of_specHom_ne_zero σPt hSF3_argsL
  -- Extract `NG, DG : MvPolynomial (Fin 9) K` with `eval (lam9Pt x) DG ≠ 0` and `G_loc = NG / DG`!
  obtain ⟨⟨NG, ⟨DG, hDG_mem⟩⟩, hGL_mk⟩ :=
    IsLocalization.mk'_surjective (nonvanHom σPt) G_loc
  have hDG_pt : eval (lam9Pt x) DG ≠ 0 := hDG_mem
  have hDG_ne : DG ≠ 0 := fun h0 ↦ hDG_pt (by rw [h0, map_zero])
  have hGD_eq : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) NG /
      algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) DG =
      evalF3 RF3 SF3 (Xfrac (K := K) (2 : Fin 9)) (Xfrac (K := K) (5 : Fin 9)) (lam9Frac R9 S9) -
      f3_9Frac RF3 SF3 := by
    rw [← hGL_toFrac, ← hGL_mk]
    have hmul := congrArg (toFracHom σPt)
      (IsLocalization.mk'_spec' (LocalHom σPt) NG ⟨DG, hDG_mem⟩)
    rw [map_mul, toFracHom_algebraMap, toFracHom_algebraMap] at hmul
    have hmD : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) DG ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hDG_ne)
    exact (div_eq_iff hmD).mpr (by linear_combination -hmul)
  -- Step 2: Specialize to `s₁ = s₀` (`update id 2 1`) to prove `rename (update id 2 1) NG = 0`!
  have hDG_diag : rename (update (id : Fin 9 → Fin 9) 2 1) DG ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (lam9Pt x)) h0
    rw [eval_rename, map_zero,
      show lam9Pt x ∘ update (id : Fin 9 → Fin 9) 2 1 = lam9Pt x by funext i; fin_cases i <;> rfl] at hev
    exact hDG_pt hev
  have hNG_diag : rename (update (id : Fin 9 → Fin 9) 2 1) NG = 0 := by
    let σDiag : MvPolynomial (Fin 9) K →ₐ[K] FractionRing (MvPolynomial (Fin 9) K) :=
      aeval (fun i : Fin 9 ↦ Xfrac (K := K) (update (id : Fin 9 → Fin 9) 2 1 i))
    have hσD (P : MvPolynomial (Fin 9) K) :
        σDiag P = algebraMap (MvPolynomial (Fin 9) K) _ (rename (update (id : Fin 9 → Fin 9) 2 1) P) := by
      rw [algebraMap_rename_eq_aeval]
    have hS9_diag : σDiag S9 ≠ 0 := by
      rw [hσD]
      refine IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_)
      have hev := congrArg (MvPolynomial.eval (lam9Pt x)) h0
      rw [eval_rename, map_zero,
        show lam9Pt x ∘ update (id : Fin 9 → Fin 9) 2 1 = lam9Pt x by funext i; fin_cases i <;> rfl] at hev
      exact hS9_eval hev
    have hSF3_diag : σDiag (rename f3In9 SF3) ≠ 0 := by
      rw [hσD]
      refine IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_)
      have hev := congrArg (MvPolynomial.eval (lam9Pt x)) h0
      rw [eval_rename, eval_rename, map_zero,
        show (lam9Pt x ∘ update (id : Fin 9 → Fin 9) 2 1) ∘ f3In9 = ![x 1, x 2, x 3] by
          funext i; fin_cases i <;> rfl] at hev
      exact hSF3_eval hev
    have hDG_diag_σ : σDiag DG ≠ 0 := by
      rw [hσD]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hDG_diag)
    let lamD : LocalHom σDiag := mkLocal σDiag R9 S9 hS9_diag
    have hlamD_spec : specHom σDiag lamD = Xfrac (K := K) (6 : Fin 9) := by
      rw [specHom_mkLocal, hσD, hσD, hdiag9, map_mul]
      have hm : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K))
          (rename (update (id : Fin 9 → Fin 9) 2 1) S9) ≠ 0 := by rwa [← hσD]
      rw [mul_div_cancel_right₀ _ hm]; rfl
    let argsD : Fin 3 → LocalHom σDiag :=
      ![algebraMap (MvPolynomial (Fin 9) K) (LocalHom σDiag) (X 2),
        algebraMap (MvPolynomial (Fin 9) K) (LocalHom σDiag) (X 5), lamD]
    have hargsD_spec : (fun i ↦ specHom σDiag (argsD i)) =
        ![Xfrac (K := K) (1 : Fin 9), Xfrac (K := K) (5 : Fin 9), Xfrac (K := K) (6 : Fin 9)] := by
      funext i; fin_cases i
      · change specHom σDiag (algebraMap (MvPolynomial (Fin 9) K) (LocalHom σDiag) (X 2)) = Xfrac (K := K) (1 : Fin 9)
        rw [specHom_algebraMap]; simp [σDiag]
      · change specHom σDiag (algebraMap (MvPolynomial (Fin 9) K) (LocalHom σDiag) (X 5)) = Xfrac (K := K) (5 : Fin 9)
        rw [specHom_algebraMap]; simp [σDiag]
      · exact hlamD_spec
    have hargsD_toFrac : (fun i ↦ toFracHom σDiag (argsD i)) =
        ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] := by
      funext i; fin_cases i <;> simp [argsD, lamD, toFracHom_mkLocal, Xfrac, lam9Frac]
    have haev_spec (P : MvPolynomial (Fin 3) K) :
        specHom σDiag (aeval argsD P) =
          algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 P) := by
      rw [← AlgHom.comp_apply, comp_aeval, algebraMap_rename_eq_aeval]
      have hfn : (fun i ↦ specHom σDiag (argsD i)) = (fun i ↦ Xfrac (K := K) (f3In9 i)) := by
        rw [hargsD_spec]; funext i; fin_cases i <;> rfl
      exact congrArg (fun f ↦ aeval (R := K) f P) hfn
    have hSF3_argsD : specHom σDiag (aeval argsD SF3) ≠ 0 := by
      rw [haev_spec]
      have hfix : rename (update (id : Fin 9 → Fin 9) 2 1) (rename f3In9 SF3) = rename f3In9 SF3 := by
        rw [rename_rename]
        exact congrArg (fun f ↦ rename f SF3) (by funext i; fin_cases i <;> rfl)
      rw [← hfix, ← hσD]; exact hSF3_diag
    let GD : LocalHom σDiag :=
      divLocal σDiag (aeval argsD RF3) (aeval argsD SF3) hSF3_argsD -
      mkLocal σDiag (rename f3In9 RF3) (rename f3In9 SF3) hSF3_diag
    have hGD_eq_loc : toFracHom σDiag (mkLocal σDiag NG DG hDG_diag_σ) = toFracHom σDiag GD := by
      rw [toFracHom_mkLocal, hGD_eq]
      simp only [GD, map_sub, toFracHom_divLocal, toFracHom_mkLocal, evalF3, f3_9Frac]
      congr 1
      have ha (P : MvPolynomial (Fin 3) K) :
          toFracHom σDiag (aeval argsD P) =
            aeval ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        exact congrArg (fun f ↦ aeval (R := K) f P) hargsD_toFrac
      rw [ha RF3, ha SF3]
    have hloc_eq : mkLocal σDiag NG DG hDG_diag_σ = GD :=
      toFracHom_injective σDiag hGD_eq_loc
    have hsp := congrArg (specHom σDiag) hloc_eq
    simp only [GD, map_sub, specHom_mkLocal, specHom_divLocal, haev_spec] at hsp
    have hfix (P : MvPolynomial (Fin 3) K) :
        σDiag (rename f3In9 P) = algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 P) := by
      rw [hσD, rename_rename]
      exact congrArg (algebraMap (MvPolynomial (Fin 9) K) _)
        (congrArg (fun f ↦ rename f P) (by funext i; fin_cases i <;> rfl))
    rw [hfix RF3, hfix SF3, sub_self, div_eq_zero_iff] at hsp
    have hNG_σ : σDiag NG = 0 := hsp.resolve_right hDG_diag_σ
    rw [hσD] at hNG_σ
    exact IsFractionRing.injective (MvPolynomial (Fin 9) K) _ (hNG_σ.trans (map_zero _).symm)
  -- Step 3: Show `D9frac(NG / DG) = 0` where `D9 = AF * ∂_1 - BF * ∂_6`, and conclude `NG = 0`!
  let AF : MvPolynomial (Fin 9) K := rename f3In9 (polyDerivNum RF3 SF3 2)
  let BF : MvPolynomial (Fin 9) K := rename f3In9 (polyDerivNum RF3 SF3 0)
  have hAF_fix : rename (update (id : Fin 9 → Fin 9) 2 1) AF = AF := by
    simp only [AF, rename_rename]
    exact congrArg (fun f ↦ rename f (polyDerivNum RF3 SF3 2)) (by funext i; fin_cases i <;> rfl)
  have hAF_ne : rename (update (id : Fin 9 → Fin 9) 2 1) AF ≠ 0 := by
    rw [hAF_fix]
    intro h0
    have hpd0 : polyDerivNum RF3 SF3 2 = 0 :=
      rename_injective f3In9 f3In9_injective (h0.trans (map_zero _).symm)
    have hmS : algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF3_ne)
    apply hFl3
    rw [fracDeriv_div_field 2 _ _ hmS, fracDeriv_algebraMap, fracDeriv_algebraMap, ← map_mul, ← map_mul,
      ← map_sub]
    change algebraMap _ _ (polyDerivNum RF3 SF3 2) / _ = 0
    rw [hpd0, map_zero, zero_div]
  have hSF3_9_ne : rename f3In9 SF3 ≠ 0 := fun h0 ↦
    hSF3_ne (rename_injective f3In9 f3In9_injective (h0.trans (map_zero _).symm))
  have hmSF3_9 : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K))
      (rename f3In9 SF3) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF3_9_ne)
  have hfd_f3 (i : Fin 3) :
      fracDeriv (f3In9 i) (f3_9Frac RF3 SF3) =
        algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 (polyDerivNum RF3 SF3 i)) /
        (algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 SF3)) ^ 2 := by
    rw [f3_9Frac, fracDeriv_div_field (f3In9 i) _ _ hmSF3_9, fracDeriv_algebraMap, fracDeriv_algebraMap]
    have hpd (P : MvPolynomial (Fin 3) K) :
        pderiv (f3In9 i) (rename f3In9 P) = rename f3In9 (pderiv i P) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p j ih =>
        rw [map_mul, rename_X, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ih, pderiv_X, pderiv_X]
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (f3In9_injective.ne hj)]
    simp only [hpd RF3, hpd SF3, polyDerivNum, map_sub, map_mul]
  have hD9_f3 : algebraMap (MvPolynomial (Fin 9) K) _ AF * fracDeriv 1 (f3_9Frac RF3 SF3) -
      algebraMap (MvPolynomial (Fin 9) K) _ BF * fracDeriv 6 (f3_9Frac RF3 SF3) = 0 := by
    rw [show (1 : Fin 9) = f3In9 0 from rfl, show (6 : Fin 9) = f3In9 2 from rfl,
      hfd_f3 0, hfd_f3 2]
    change algebraMap _ _ AF * (algebraMap _ _ BF / _) - algebraMap _ _ BF * (algebraMap _ _ AF / _) = 0
    ring
  have hD9_lam : algebraMap (MvPolynomial (Fin 9) K) _ AF * fracDeriv 1 (lam9Frac R9 S9) -
      algebraMap (MvPolynomial (Fin 9) K) _ BF * fracDeriv 6 (lam9Frac R9 S9) = 0 := by
    have hdet' := hdet2
    unfold det2_D at hdet'
    rw [show (1 : Fin 9) = f3In9 0 from rfl, show (6 : Fin 9) = f3In9 2 from rfl,
      hfd_f3 0, hfd_f3 2] at hdet'
    change fracDeriv 1 (lam9Frac R9 S9) * (algebraMap _ _ AF / (algebraMap _ _ (rename f3In9 SF3)) ^ 2) -
      fracDeriv 6 (lam9Frac R9 S9) * (algebraMap _ _ BF / (algebraMap _ _ (rename f3In9 SF3)) ^ 2) = 0 at hdet'
    have hsq := pow_ne_zero 2 hmSF3_9
    have hm := congrArg (· * (algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K))
      (rename f3In9 SF3)) ^ 2) hdet'
    rw [zero_mul] at hm
    field_simp [hsq] at hm
    linear_combination hm
  have hfdX9 (a b : Fin 9) : fracDeriv b (Xfrac (K := K) a) = if a = b then 1 else 0 := by
    rw [Xfrac, fracDeriv_algebraMap, pderiv_X]; by_cases h : a = b <;> simp [h]
  have hD9_comp : algebraMap (MvPolynomial (Fin 9) K) _ AF *
        fracDeriv 1 (evalF3 RF3 SF3 (Xfrac (K := K) (2 : Fin 9)) (Xfrac (K := K) (5 : Fin 9)) (lam9Frac R9 S9)) -
      algebraMap (MvPolynomial (Fin 9) K) _ BF *
        fracDeriv 6 (evalF3 RF3 SF3 (Xfrac (K := K) (2 : Fin 9)) (Xfrac (K := K) (5 : Fin 9)) (lam9Frac R9 S9)) = 0 := by
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_lam9_ne 1,
      fracDeriv_div_aeval RF3 SF3 _ hSF3_lam9_ne 6, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX9, show (2 : Fin 9) ≠ 1 by decide, show (5 : Fin 9) ≠ 1 by decide,
      show (2 : Fin 9) ≠ 6 by decide, show (5 : Fin 9) ≠ 6 by decide, ↓reduceIte, mul_zero, zero_add]
    calc algebraMap _ _ AF * (evalRatDeriv RF3 SF3 2 _ * fracDeriv 1 (lam9Frac R9 S9)) -
          algebraMap _ _ BF * (evalRatDeriv RF3 SF3 2 _ * fracDeriv 6 (lam9Frac R9 S9))
        = evalRatDeriv RF3 SF3 2 _ *
            (algebraMap _ _ AF * fracDeriv 1 (lam9Frac R9 S9) -
             algebraMap _ _ BF * fracDeriv 6 (lam9Frac R9 S9)) := by ring
      _ = 0 := by rw [hD9_lam, mul_zero]
  have hD9_GD : (AF * pderiv 1 NG - BF * pderiv 6 NG) * DG =
      NG * (AF * pderiv 1 DG - BF * pderiv 6 DG) := by
    have hmD : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) DG ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hDG_ne)
    have h0 : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) AF *
          fracDeriv (1 : Fin 9)
            (algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) NG /
             algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) DG) -
        algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) BF *
          fracDeriv (6 : Fin 9)
            (algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) NG /
             algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) DG) = 0 := by
      have hfd_sub (v : Fin 9) (a b : FractionRing (MvPolynomial (Fin 9) K)) :
          fracDeriv v (a - b) = fracDeriv v a - fracDeriv v b := by
        have h0 : fracDeriv v (0 : FractionRing (MvPolynomial (Fin 9) K)) = 0 := by
          rw [← map_zero (algebraMap (MvPolynomial (Fin 9) K) _), fracDeriv_algebraMap, map_zero, map_zero]
        have hneg : fracDeriv v (-b) = -fracDeriv v b := by
          have := congrArg (fracDeriv v) (add_neg_cancel b)
          rw [fracDeriv_add, h0] at this; linear_combination this
        rw [sub_eq_add_neg, fracDeriv_add, hneg]; ring
      rw [hGD_eq, hfd_sub, hfd_sub]
      linear_combination hD9_comp - hD9_f3
    rw [fracDeriv_div_field 1 _ _ hmD, fracDeriv_div_field 6 _ _ hmD, fracDeriv_algebraMap, fracDeriv_algebraMap,
      fracDeriv_algebraMap, fracDeriv_algebraMap] at h0
    have hsq := pow_ne_zero 2 hmD
    have hm := congrArg (· * (algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) DG) ^ 2) h0
    rw [zero_mul] at hm
    field_simp [hsq] at hm
    apply IsFractionRing.injective (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K))
    simp only [map_mul, map_sub]
    linear_combination hm
  have hBsub : BF * pderiv (6 : Fin 9) (X 1 - X 2 : MvPolynomial (Fin 9) K) = 0 := by
    rw [map_sub, pderiv_X, pderiv_X, Pi.single_eq_of_ne (by decide : (1 : Fin 9) ≠ 6),
      Pi.single_eq_of_ne (by decide : (2 : Fin 9) ≠ 6), sub_self, mul_zero]
  have hNG0 : NG = 0 :=
    eq_zero_of_derivation_ratio_zero (by decide : (1 : Fin 9) ≠ 2) AF BF NG DG hBsub
      hAF_ne hDG_diag hNG_diag hD9_GD
  have hF3_eq9 : evalF3 RF3 SF3 (Xfrac (K := K) (2 : Fin 9)) (Xfrac (K := K) (5 : Fin 9)) (lam9Frac R9 S9) =
      f3_9Frac RF3 SF3 := by
    rw [hNG0, map_zero, zero_div] at hGD_eq
    exact sub_eq_zero.mp hGD_eq.symm
  -- Step 4: Differentiate `hF3_eq9` in `l₁` (slot 6) and in `j ∉ {1, 2, 5, 6}`!
  have hF3l_at_lam_ne : evalRatDeriv RF3 SF3 2
      ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] ≠ 0 := by
    have hd6 := congrArg (fracDeriv (6 : Fin 9)) hF3_eq9
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_lam9_ne 6, Fin.sum_univ_three] at hd6
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX9, show (2 : Fin 9) ≠ 6 by decide, show (5 : Fin 9) ≠ 6 by decide,
      ↓reduceIte, mul_zero, zero_add] at hd6
    intro h0; rw [h0, zero_mul] at hd6
    have hf6_ne : fracDeriv (6 : Fin 9) (f3_9Frac RF3 SF3) ≠ 0 := by
      intro hz
      exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff f3In9 f3In9_injective hSF3_ne 2).mp hz)
    exact hf6_ne hd6.symm
  have hkill_not4 : ∀ j : Fin 9, j ∉ keep4In9 → fracDeriv j (lam9Frac R9 S9) = 0 := by
    intro j hj
    have hj_not2 : (2 : Fin 9) ≠ j := fun h ↦ hj (by subst h; decide)
    have hj_not5 : (5 : Fin 9) ≠ j := fun h ↦ hj (by subst h; decide)
    have hj_notf3 : ∀ i : Fin 3, f3In9 i ≠ j := fun i h ↦ hj (by subst h; fin_cases i <;> decide)
    have hdj := congrArg (fracDeriv j) hF3_eq9
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_lam9_ne j, Fin.sum_univ_three] at hdj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX9, hj_not2, hj_not5, ↓reduceIte, mul_zero, zero_add] at hdj
    have hrhs : fracDeriv j (f3_9Frac RF3 SF3) = 0 :=
      fracDeriv_rename_frac_eq_zero_of_notMem f3In9 hSF3_9_ne j hj_notf3
    rw [hrhs] at hdj
    exact (mul_eq_zero.mp hdj).resolve_left hF3l_at_lam_ne
  -- Step 5: Project `(R9, S9)` to 4-variable `(RH, SH)`!
  let RH := projectPoly surv4In9 invSurv4In9 (lam9Pt x) R9
  let SH := projectPoly surv4In9 invSurv4In9 (lam9Pt x) S9
  have hRH_ren : rename surv4In9 RH = evalKeep keep4In9 (lam9Pt x) R9 :=
    rename_projectPoly_eq_evalKeep keep4In9 surv4In9 invSurv4In9 invSurv4In9_spec _ _
  have hSH_ren : rename surv4In9 SH = evalKeep keep4In9 (lam9Pt x) S9 :=
    rename_projectPoly_eq_evalKeep keep4In9 surv4In9 invSurv4In9 invSurv4In9_spec _ _
  have hcross4_9 : R9 * rename surv4In9 SH = rename surv4In9 RH * S9 := by
    rw [hRH_ren, hSH_ren]
    exact evalKeep_cross_eq keep4In9 (lam9Pt x) R9 S9 hS9_ne hkill_not4
  have hpt4 : lam9Pt x ∘ surv4In9 = ![x 1, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have hSH_eval : eval ![x 1, x 1, x 2, x 3] SH ≠ 0 := by
    rw [← hpt4, ← eval_rename, hSH_ren, eval_evalKeep_self]; exact hS9_eval
  have hSH_ne : SH ≠ 0 := fun h0 ↦ hSH_eval (by rw [h0, map_zero])
  have hRH_eval : eval ![x 1, x 1, x 2, x 3] RH / eval ![x 1, x 1, x 2, x 3] SH = x 3 := by
    rw [← hpt4, ← eval_rename, ← eval_rename, hRH_ren, hSH_ren, eval_evalKeep_self, eval_evalKeep_self]
    exact hR9_eval
  have hdegH : RH.degreeOf 1 ≤ 1 ∧ SH.degreeOf 1 ≤ 1 := by
    have hs1 : surv4In9 1 = 2 := rfl
    refine ⟨?_, ?_⟩
    · rw [← degreeOf_rename_of_injective surv4In9_injective 1 RH, hs1, hRH_ren]
      exact (evalKeep_degreeOf_le keep4In9 (lam9Pt x) R9 2).trans hdegR
    · rw [← degreeOf_rename_of_injective surv4In9_injective 1 SH, hs1, hSH_ren]
      exact (evalKeep_degreeOf_le keep4In9 (lam9Pt x) S9 2).trans hdegS
  have hdiagH : rename (update (id : Fin 4 → Fin 4) 1 0) RH =
      X 3 * rename (update (id : Fin 4 → Fin 4) 1 0) SH := by
    have hcomp : update (id : Fin 9 → Fin 9) 2 1 ∘ surv4In9 =
        surv4In9 ∘ update (id : Fin 4 → Fin 4) 1 0 := by funext i; fin_cases i <;> decide
    have h1 := congrArg (rename (update (id : Fin 9 → Fin 9) 2 1)) hcross4_9
    rw [map_mul, map_mul, hdiag9, rename_rename, rename_rename, hcomp, ← rename_rename,
      ← rename_rename] at h1
    have hS9_d_ne : rename (update (id : Fin 9 → Fin 9) 2 1) S9 ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (lam9Pt x)) h0
      rw [eval_rename, map_zero,
        show lam9Pt x ∘ update (id : Fin 9 → Fin 9) 2 1 = lam9Pt x by funext i; fin_cases i <;> rfl] at hev
      exact hS9_eval hev
    have hmul : rename surv4In9 (rename (update (id : Fin 4 → Fin 4) 1 0) RH) =
        rename surv4In9 (X 3 * rename (update (id : Fin 4 → Fin 4) 1 0) SH) := by
      rw [map_mul, rename_X, show surv4In9 3 = 6 by rfl]
      exact mul_right_cancel₀ hS9_d_ne (by linear_combination -h1)
    exact rename_injective surv4In9 surv4In9_injective hmul
  have hcross4_14 : lamStarNum14 Q RF3 SF3 * rename surv4In14 SH =
      rename surv4In14 RH * lamStarDen14 Q RF3 SF3 := by
    have h9 := congrArg (rename surv9Idx) hcross4_9
    rw [map_mul, map_mul, rename_rename, rename_rename, surv9Idx_comp_surv4In9] at h9
    have hS9_14_ne : rename surv9Idx S9 ≠ 0 := fun h0 ↦
      hS9_ne (rename_injective surv9Idx surv9Idx_injective (h0.trans (map_zero _).symm))
    have hmul : (lamStarNum14 Q RF3 SF3 * rename surv4In14 SH) * rename surv9Idx S9 =
        (rename surv4In14 RH * lamStarDen14 Q RF3 SF3) * rename surv9Idx S9 := by
      calc (lamStarNum14 Q RF3 SF3 * rename surv4In14 SH) * rename surv9Idx S9
          = (lamStarNum14 Q RF3 SF3 * rename surv9Idx S9) * rename surv4In14 SH := by ring
        _ = (rename surv9Idx R9 * lamStarDen14 Q RF3 SF3) * rename surv4In14 SH := by rw [hcross9]
        _ = (rename surv9Idx R9 * rename surv4In14 SH) * lamStarDen14 Q RF3 SF3 := by ring
        _ = (rename surv4In14 RH * rename surv9Idx S9) * lamStarDen14 Q RF3 SF3 := by rw [h9]
        _ = (rename surv4In14 RH * lamStarDen14 Q RF3 SF3) * rename surv9Idx S9 := by ring
    exact mul_right_cancel₀ hS9_14_ne hmul
  -- Transfer `hF3_eq9` back down along the injective embedding `emb4 : K(4) →ₐ[K] K(9)`!
  let emb4 := liftAlgHomOfAlgIndep (fun i : Fin 4 ↦ Xfrac (K := K) (surv4In9 i)) (fun F hF ↦ by
    rw [← algebraMap_rename_eq_aeval] at hF
    exact rename_injective surv4In9 surv4In9_injective
      (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
  have hemb4_X (i : Fin 4) : emb4 (Xfrac (K := K) i) = Xfrac (K := K) (surv4In9 i) := by
    rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
  have hemb4_H : emb4 (hFrac RH SH) = lam9Frac R9 S9 := by
    rw [hFrac, map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
      ← algebraMap_rename_eq_aeval, ← algebraMap_rename_eq_aeval, lam9Frac]
    have hm1 : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K))
        (rename surv4In9 SH) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        hSH_ne (rename_injective surv4In9 surv4In9_injective (h0.trans (map_zero _).symm)))
    have hm2 : algebraMap (MvPolynomial (Fin 9) K) (FractionRing (MvPolynomial (Fin 9) K)) S9 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS9_ne)
    rw [div_eq_div_iff hm1 hm2, ← map_mul, ← map_mul]
    exact congrArg (algebraMap (MvPolynomial (Fin 9) K) _) hcross4_9.symm
  have haev4 (P : MvPolynomial (Fin 3) K) :
      emb4 (aeval ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] P) =
        aeval ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] P := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have hfn : (emb4 ∘ ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH]) =
        ![Xfrac (K := K) (2 : Fin 9), Xfrac (K := K) (5 : Fin 9), lam9Frac R9 S9] := by
      funext i; fin_cases i
      · exact hemb4_X 1
      · exact hemb4_X 2
      · exact hemb4_H
    exact congrArg (fun f ↦ aeval (R := K) f P) hfn
  have hSF3_H4_ne : aeval ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] SF3 ≠ 0 := by
    intro h0; apply hSF3_lam9_ne; rw [← haev4 SF3, h0, map_zero]
  have hH_id : evalF3 RF3 SF3 (Xfrac (K := K) (1 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (hFrac RH SH) =
      evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4)) := by
    apply emb4.toRingHom.injective
    change emb4 (evalF3 RF3 SF3 _ _ _) = emb4 (evalF3 RF3 SF3 _ _ _)
    rw [evalF3, evalF3, map_div₀, map_div₀, haev4 RF3, haev4 SF3]
    have haev4_rhs (P : MvPolynomial (Fin 3) K) :
        emb4 (aeval ![Xfrac (K := K) (0 : Fin 4), Xfrac (K := K) (2 : Fin 4), Xfrac (K := K) (3 : Fin 4)] P) =
          algebraMap (MvPolynomial (Fin 9) K) _ (rename f3In9 P) := by
      rw [← AlgHom.comp_apply, comp_aeval, algebraMap_rename_eq_aeval]
      have hfn : (emb4 ∘ ![Xfrac (K := K) (0 : Fin 4), Xfrac (K := K) (2 : Fin 4), Xfrac (K := K) (3 : Fin 4)]) =
          (fun i ↦ Xfrac (K := K) (f3In9 i)) := by
        funext i; fin_cases i
        · exact hemb4_X 0
        · exact hemb4_X 2
        · exact hemb4_X 3
      exact congrArg (fun f ↦ aeval (R := K) f P) hfn
    rw [haev4_rhs RF3, haev4_rhs SF3]
    exact hF3_eq9
  exact ⟨RH, SH, hSH_eval, hRH_eval, hdegH.1, hdegH.2, hdiagH, hcross4_14, hSF3_H4_ne, hH_id⟩

end PDEAndH4

/-! ## Section 2: Unconditional Exclusion of Case (ii-b-1) (`F3_{s₀} = 0`) -/

section CaseIIb1

private theorem low26Col_inj_b1 (m : Fin 5) : Function.Injective (low26Col m) := by
  fin_cases m <;> decide

private theorem low26Col_lt25_free (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (r : Fin 15) :
    (low26Col m r).1 < 25 := by
  rcases hm with rfl | rfl | rfl <;> (fin_cases r <;> decide)

private theorem low26Col_lt25_01 (m : Fin 5) (hm : m = 0 ∨ m = 1) (r : Fin 15) (hr : r ≠ 11) :
    (low26Col m r).1 < 25 := by
  rcases hm with rfl | rfl <;> (fin_cases r <;> first | exact (hr rfl).elim | decide)

private def hhCols0 : Fin 14 → Fin 25 :=
  ![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16, 24, 23, 22]

private theorem hhCols0_inj : Function.Injective hhCols0 := by decide

private theorem eval_eq_aeval_b1 {σ : Type*} (f : σ → K) (P : MvPolynomial σ K) :
    eval f P = aeval f P := rfl

private theorem hhCols0_direct (i : Fin 14) (hi : i.1 < 11) :
    (upper26Direct 0 ⟨i.1, hi⟩).1 = (hhCols0 i).1 := by
  revert i hi; decide

private theorem hhCols0_upper_zero :
    (∀ (j : Fin 14), 11 < j.1 → ∀ r : Fin 15, (low26Col 2 r).1 ≠ (hhCols0 j).1) ∧
    (∀ (j : Fin 14), 12 < j.1 → ∀ r : Fin 15, (low26Col 3 r).1 ≠ (hhCols0 j).1) := by
  decide

private def hhLow0Cols : Fin 15 → Fin 25 := ![0, 2, 3, 4, 5, 15, 14, 13, 12, 11, 10, 24, 23, 22, 17]
private def hhLow1Cols : Fin 15 → Fin 25 := ![0, 1, 3, 4, 5, 15, 14, 13, 9, 8, 7, 21, 20, 19, 17]
private def hhPerm01 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 11]

private theorem hhLow0Cols_inj : Function.Injective hhLow0Cols := by decide
private theorem hhLow1Cols_inj : Function.Injective hhLow1Cols := by decide
private theorem hhPerm01_inj : Function.Injective hhPerm01 := by decide

private theorem hhLow0Cols_match (i : Fin 15) (hi : i.1 < 14) :
    (low26Col 0 (hhPerm01 i)).1 = (hhLow0Cols i).1 := by
  fin_cases i <;> first | decide | simp at hi

private theorem hhLow1Cols_match (i : Fin 15) (hi : i.1 < 14) :
    (low26Col 1 (hhPerm01 i)).1 = (hhLow1Cols i).1 := by
  fin_cases i <;> first | decide | simp at hi

private def hhPermW : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 12, 5, 11]
private def hhColsW : Fin 15 → Fin 25 := ![5, 9, 12, 14, 15, 24, 23, 21, 20, 18, 16, 6, 17, 19, 22]

private theorem hhPermW_inj : Function.Injective hhPermW := by decide
private theorem hhColsW_inj : Function.Injective hhColsW := by decide

private theorem hhPermW_lt11 (i : Fin 15) (hi : i.1 < 10) : (hhPermW i).1 < 11 := by
  fin_cases i <;> first | decide | simp at hi

private theorem hhPermW_ne13 (i : Fin 15) (hi : i.1 < 10) : hhPermW i ≠ 13 := by
  fin_cases i <;> first | decide | simp at hi

private theorem hhColsW_direct (i : Fin 15) (hi : i.1 < 10) :
    (upper26Direct 4 ⟨(hhPermW i).1, hhPermW_lt11 i hi⟩).1 = (hhColsW i).1 := by
  revert i hi; decide

/-- **Case (ii-b-1) (`F3_{s₀} = 0`):**
1. From `hH_id` and `hFs0 = 0`, prove `RH = X 3 * SH` (`H = l₁`), and project `F3` to 2 variables
   `F2(w₀₁, l₁)`.
2. Construct the 25-variable chart `HH` (`0..24`, solving `25 = y234 = revRoot(X^(1)', z₂)`),
   specializing directly at `baseInit26 x` so all 5 lower `A₁₅(X^(m))` and both upper `A₁₅(Ψ₀)`,
   `A₁₅(Ψ₄)` are nonzero!
3. Prove `(Ψ₄|_{l₁=l₂}, y012)` has a strictly lower-triangular `15×15` Jacobian on `HH`, lifting
   `tau(Ψ₄) = F2(y012, z₁)` to `K(15)` where `∂_{l₀}` (`fracDeriv 11`) vanishes identically —
   contradicting `eval_revRootDen11_layered` (`hg0 : normG Q x 0 ≠ 0`)! -/
theorem false_of_caseIIb_Fs0_eq_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (_hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hFs0 : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) = 0)
    {RH SH : MvPolynomial (Fin 4) K}
    (hSH_eval : eval ![x 1, x 1, x 2, x 3] SH ≠ 0)
    (hdiagH : rename (update (id : Fin 4 → Fin 4) 1 0) RH =
      X 3 * rename (update (id : Fin 4 → Fin 4) 1 0) SH)
    (hcross4_14 : lamStarNum14 Q RF3 SF3 * rename surv4In14 SH =
      rename surv4In14 RH * lamStarDen14 Q RF3 SF3)
    (hSF3_H4_ne : aeval ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] SF3 ≠ 0)
    (hH_id : evalF3 RF3 SF3 (Xfrac (K := K) (1 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (hFrac RH SH) =
      evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4))) :
    False := by
  have hSF3_ne : SF3 ≠ 0 := fun h0 ↦ hSF3_eval (by rw [h0, map_zero])
  have hSH_ne : SH ≠ 0 := fun h0 ↦ hSH_eval (by rw [h0, map_zero])
  have hmSF3_3 : algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF3_ne)
  -- Step 1: `hFs0 = 0` ⇒ `RH = X 3 * SH` (`H = l₁`) and 2-variable `(RF2, SF2)` for `F3`!
  have hpd0_zero : polyDerivNum RF3 SF3 0 = 0 := by
    have h0 := hFs0
    rw [fracDeriv_div_field 0 _ _ hmSF3_3, fracDeriv_algebraMap, fracDeriv_algebraMap, ← map_mul, ← map_mul,
      ← map_sub, div_eq_zero_iff] at h0
    have hnum := h0.resolve_right (pow_ne_zero 2 hmSF3_3)
    exact IsFractionRing.injective (MvPolynomial (Fin 3) K) _ (hnum.trans (map_zero _).symm)
  have hfdX4 (a b : Fin 4) : fracDeriv b (Xfrac (K := K) a) = if a = b then 1 else 0 := by
    rw [Xfrac, fracDeriv_algebraMap, pderiv_X]
    by_cases h : a = b
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, map_zero]; simp [h]
  have hF3l_H4_ne : evalRatDeriv RF3 SF3 2
      ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] ≠ 0 := by
    have hd3 := congrArg (fracDeriv (3 : Fin 4)) hH_id
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_H4_ne 3, Fin.sum_univ_three] at hd3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX4, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      ↓reduceIte, mul_zero, zero_add] at hd3
    intro h0; rw [h0, zero_mul] at hd3
    have hrhs_ne : fracDeriv (3 : Fin 4)
        (evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4))) ≠ 0 := by
      have hren : evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4)) =
          algebraMap (MvPolynomial (Fin 4) K) _ (rename ![0, 2, 3] RF3) /
            algebraMap (MvPolynomial (Fin 4) K) _ (rename ![0, 2, 3] SF3) := by
        rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![0, 2, 3] : Fin 3 → Fin 4) i)) =
            ![Xfrac (K := K) (0 : Fin 4), Xfrac (K := K) (2 : Fin 4), Xfrac (K := K) (3 : Fin 4)] := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      rw [hren]; intro hz
      exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff (![0, 2, 3] : Fin 3 → Fin 4) (by decide) hSF3_ne 2).mp hz)
    exact hrhs_ne hd3.symm
  have hH_s1_zero : fracDeriv (1 : Fin 4) (hFrac RH SH) = 0 := by
    have hd1 := congrArg (fracDeriv (1 : Fin 4)) hH_id
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_H4_ne 1, Fin.sum_univ_three] at hd1
    have hder0 : evalRatDeriv RF3 SF3 0
        ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] = 0 := by
      simp [evalRatDeriv, hpd0_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hder0, zero_mul, zero_add, hfdX4, show (2 : Fin 4) ≠ 1 by decide,
      ↓reduceIte, mul_zero] at hd1
    have hrhs0 : fracDeriv (1 : Fin 4)
        (evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4))) = 0 := by
      have hren : evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4)) =
          algebraMap (MvPolynomial (Fin 4) K) _ (rename ![0, 2, 3] RF3) /
            algebraMap (MvPolynomial (Fin 4) K) _ (rename ![0, 2, 3] SF3) := by
        rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![0, 2, 3] : Fin 3 → Fin 4) i)) =
            ![Xfrac (K := K) (0 : Fin 4), Xfrac (K := K) (2 : Fin 4), Xfrac (K := K) (3 : Fin 4)] := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      rw [hren]
      have hS_ne : rename (![0, 2, 3] : Fin 3 → Fin 4) SF3 ≠ 0 := fun h0 ↦
        hSF3_ne (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
      exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS_ne 1 fun t ↦ by fin_cases t <;> decide
    rw [hrhs0] at hd1
    exact (mul_eq_zero.mp hd1).resolve_left hF3l_H4_ne
  have hRH_eq : RH = X 3 * SH := by
    have hmSH : algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SH ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSH_ne)
    have hpd1 : pderiv 1 RH * SH = RH * pderiv 1 SH := by
      have h0 := hH_s1_zero
      rw [hFrac, fracDeriv_div_field 1 _ _ hmSH, fracDeriv_algebraMap, fracDeriv_algebraMap,
        ← map_mul, ← map_mul, ← map_sub, div_eq_zero_iff] at h0
      have hnum := h0.resolve_right (pow_ne_zero 2 hmSH)
      have hp := IsFractionRing.injective (MvPolynomial (Fin 4) K) _ (hnum.trans (map_zero _).symm)
      linear_combination hp
    have hD : pderiv 1 (RH - X 3 * SH) * SH = (RH - X 3 * SH) * pderiv 1 SH := by
      rw [map_sub, pderiv_mul, pderiv_X, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), zero_mul,
        zero_add]
      linear_combination hpd1
    have hSH_diag : rename (update (id : Fin 4 → Fin 4) 1 0) SH ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval ![x 1, x 1, x 2, x 3]) h0
      rw [eval_rename, map_zero,
        show (![x 1, x 1, x 2, x 3] : Fin 4 → K) ∘ update (id : Fin 4 → Fin 4) 1 0 = ![x 1, x 1, x 2, x 3] by
          funext i; fin_cases i <;> rfl] at hev
      exact hSH_eval hev
    have hdiff_diag : rename (update (id : Fin 4 → Fin 4) 1 0) (RH - X 3 * SH) = 0 := by
      rw [map_sub, map_mul, rename_X, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
        id_eq, hdiagH, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pderiv_ratio_zero (by decide : (0 : Fin 4) ≠ 1)
      (RH - X 3 * SH) SH hSH_diag hdiff_diag hD)
  -- Project `F3` to 2-variable `(RF2, SF2)` independent of `s₀` (slot 0 of `Fin 3`)!
  let keep2In3 : Finset (Fin 3) := {1, 2}
  let inv2In3 : Fin 3 → Option (Fin 2) := ![none, some 0, some 1]
  have hspec23 : ∀ j : Fin 3, (j ∈ keep2In3 ∧ ∃ i : Fin 2, inv2In3 j = some i ∧ Fin.succ i = j) ∨
      (j ∉ keep2In3 ∧ inv2In3 j = none) := by
    intro j; fin_cases j
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inl ⟨by decide, 0, rfl, rfl⟩
    · exact Or.inl ⟨by decide, 1, rfl, rfl⟩
  let RF2 := projectPoly Fin.succ inv2In3 ![x 1, x 2, x 3] RF3
  let SF2 := projectPoly Fin.succ inv2In3 ![x 1, x 2, x 3] SF3
  have hRF2_ren : rename Fin.succ RF2 = evalKeep keep2In3 ![x 1, x 2, x 3] RF3 :=
    rename_projectPoly_eq_evalKeep keep2In3 Fin.succ inv2In3 hspec23 _ _
  have hSF2_ren : rename Fin.succ SF2 = evalKeep keep2In3 ![x 1, x 2, x 3] SF3 :=
    rename_projectPoly_eq_evalKeep keep2In3 Fin.succ inv2In3 hspec23 _ _
  have hcross23 : RF3 * rename Fin.succ SF2 = rename Fin.succ RF2 * SF3 := by
    rw [hRF2_ren, hSF2_ren]
    refine evalKeep_cross_eq keep2In3 ![x 1, x 2, x 3] RF3 SF3 hSF3_ne fun j hj ↦ ?_
    have hj0 : j = 0 := by fin_cases j <;> first | rfl | exact (hj (by decide)).elim
    subst hj0; exact hFs0
  have hSF2_eval : eval ![x 2, x 3] SF2 ≠ 0 := by
    rw [show (![x 2, x 3] : Fin 2 → K) = ![x 1, x 2, x 3] ∘ Fin.succ by funext i; fin_cases i <;> rfl,
      ← eval_rename, hSF2_ren, eval_evalKeep_self]
    exact hSF3_eval
  -- Step 2: Build the 25-variable chart `HH` (`0..24`, solving `25 = y234 = revRoot(X^(1)', z₂)`)!
  let ptHH : Fin 25 → K := fun j ↦ baseInit26 x ⟨j.1, by omega⟩
  let σHH : MvPolynomial (Fin 25) K →ₐ[K] K := aeval ptHH
  have hA2_pt : eval (fun r : Fin 15 ↦ ptHH ⟨(low26Col 2 r).1, by
      have : (low26Col 2 r).1 < 25 := by fin_cases r <;> decide
      exact this⟩) (n01A15 Q) ≠ 0 := by
    have hpt2 : (fun r : Fin 15 ↦ ptHH ⟨(low26Col 2 r).1, by fin_cases r <;> decide⟩) =
        fun r : Fin 15 ↦ baseInit26 x (low26Col 2 r) := by funext r; rfl
    rw [hpt2, eval_eq_aeval_b1, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA]
    exact hA
  let low2Idx : Fin 15 → Fin 25 := fun r ↦ ⟨(low26Col 2 r).1, by fin_cases r <;> decide⟩
  have hA2_σ : σHH (rename low2Idx (n01A15 Q)) ≠ 0 := by
    change eval ptHH (rename low2Idx (n01A15 Q)) ≠ 0
    rw [eval_rename]; exact hA2_pt
  have hB_eq_x4 : eval x (allDegB Q) = -eval x (allDegA Q) * x4Val Q x := by
    have hden0 : eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) 11 (x4Val Q x)) (revRootDen Q 11) ≠ 0 := by
      rw [eval_revRootDen11_layered hMA hA (0 : Fin 5)]
      exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
    have hlin := revRoot_linear_eq (E := K) hMA 11 (fun r ↦ baseInit26 x (low26Col 0 r)) (x4Val Q x) hden0
    dsimp only at hlin
    simp only [← eval_eq_aeval_b1] at hlin
    rw [eval_revRoot_layered_eq hMA hΔ hα hA hg0 0, update_eq_self, eval_eq_aeval_b1, eval_eq_aeval_b1,
      ← initPull_lowerA4 hMA, ← initPull_lowerB4 hMA, ← eval_baseInit_eq_initPull, ← eval_baseInit_eq_initPull,
      eval_baseInit_lowerA4 hMA x 0, eval_baseInit_lowerB4 hMA x 0] at hlin
    linear_combination hlin
  let z2L : LocalHom σHH := mkLocal σHH (-rename low2Idx (n01B15 Q)) (rename low2Idx (n01A15 Q)) hA2_σ
  have hz2L_spec : specHom σHH z2L = x4Val Q x := by
    rw [specHom_mkLocal, map_neg]
    change -(eval ptHH (rename low2Idx (n01B15 Q))) / eval ptHH (rename low2Idx (n01A15 Q)) = x4Val Q x
    rw [eval_rename, eval_rename]
    have hpt2 : ptHH ∘ low2Idx = fun r : Fin 15 ↦ baseInit26 x (low26Col 2 r) := by funext r; rfl
    rw [hpt2, eval_eq_aeval_b1, eval_eq_aeval_b1, ← initPull_lowerB4 hMA, ← initPull_lowerA4 hMA,
      ← eval_baseInit_eq_initPull, ← eval_baseInit_eq_initPull, eval_baseInit_lowerB4 hMA x 2,
      eval_baseInit_lowerA4 hMA x 2, hB_eq_x4]
    field_simp [hA]
  let low1ArgsL : Fin 15 → LocalHom σHH := fun r ↦
    if hr : r = 11 then z2L
    else algebraMap (MvPolynomial (Fin 25) K) (LocalHom σHH)
      (X ⟨(low26Col 1 r).1, by fin_cases r <;> first | exact (hr rfl).elim | decide⟩)
  have hlow1ArgsL_spec : (fun r ↦ specHom σHH (low1ArgsL r)) =
      update (fun r : Fin 15 ↦ baseInit26 x (low26Col 1 r)) 11 (x4Val Q x) := by
    funext r
    by_cases hr : r = 11
    · subst hr; simp [low1ArgsL, hz2L_spec]
    · simp only [low1ArgsL, hr, ↓reduceDIte, specHom_algebraMap, Function.update_of_ne hr]
      simp [σHH, ptHH]
  have hden1_spec : specHom σHH (aeval low1ArgsL (revRootDen Q 11)) ≠ 0 := by
    rw [← AlgHom.comp_apply, comp_aeval]
    change eval (fun r ↦ specHom σHH (low1ArgsL r)) (revRootDen Q 11) ≠ 0
    rw [hlow1ArgsL_spec, eval_revRootDen11_layered hMA hA 1]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  let y234L : LocalHom σHH :=
    divLocal σHH (aeval low1ArgsL (revRootNum Q 11)) (aeval low1ArgsL (revRootDen Q 11)) hden1_spec
  have hy234L_spec : specHom σHH y234L = baseInit26 x 25 := by
    rw [specHom_divLocal]
    have ha (P : MvPolynomial (Fin 15) K) :
        specHom σHH (aeval low1ArgsL P) =
          eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col 1 r)) 11 (x4Val Q x)) P := by
      rw [← AlgHom.comp_apply, comp_aeval, eval_eq_aeval_b1]
      exact congrArg (fun f ↦ aeval (R := K) f P) hlow1ArgsL_spec
    rw [ha, ha, eval_revRoot_layered_eq hMA hΔ hα hA hg0 1]; rfl
  let yHHL : Fin 26 → LocalHom σHH := fun c ↦
    if hc : c.1 < 25 then algebraMap (MvPolynomial (Fin 25) K) (LocalHom σHH) (X ⟨c.1, hc⟩)
    else y234L
  have hyHHL_spec : ∀ c : Fin 26, specHom σHH (yHHL c) = baseInit26 x c := by
    intro c
    by_cases hc : c.1 < 25
    · simp [yHHL, hc, specHom_algebraMap, σHH, ptHH]
    · have hc25 : c = 25 := by ext; omega
      subst hc25; simp [yHHL, hy234L_spec]
  let yHH : Fin 26 → FractionRing (MvPolynomial (Fin 25) K) := fun c ↦ toFracHom σHH (yHHL c)
  have hyHH_lt25 (c : Fin 26) (hc : c.1 < 25) : yHH c = Xfrac (K := K) ⟨c.1, hc⟩ := by
    simp [yHH, yHHL, hc, Xfrac]
  -- All 5 lower `A₁₅(X^(m)|HH)` are nonzero via `specHom σHH`!
  have hA_low_spec (m : Fin 5) :
      specHom σHH (initPull (K := K) yHHL (lowerA4 (polyFn Q) m)) ≠ 0 := by
    have hcomp : specHom σHH (initPull (K := K) yHHL (lowerA4 (polyFn Q) m)) =
        initPull (K := K) (baseInit26 x) (lowerA4 (polyFn Q) m) := by
      change ((specHom σHH).comp (initPull (K := K) yHHL)) _ = _
      congr 1; apply MvPolynomial.algHom_ext; intro M
      simp [initPull, hyHHL_spec]
    rw [hcomp, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA]
    exact hA
  have hA_low (m : Fin 5) : initPull (K := K) yHH (lowerA4 (polyFn Q) m) ≠ 0 := by
    have hcomp : toFracHom σHH (initPull (K := K) yHHL (lowerA4 (polyFn Q) m)) =
        initPull (K := K) yHH (lowerA4 (polyFn Q) m) := by
      change ((toFracHom σHH).comp (initPull (K := K) yHHL)) _ = _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, yHH]
    rw [← hcomp]
    exact toFracHom_ne_zero_of_specHom_ne_zero σHH (hA_low_spec m)
  -- Lower `z_m` abbreviations and `z₁ = z₂` on `HH`!
  let xLow (m : Fin 5) : Fin 15 → FractionRing (MvPolynomial (Fin 25) K) :=
    fun r ↦ yHH (low26Col m r)
  have hAm_15 (m : Fin 5) : aeval (xLow m) (n01A15 Q) ≠ 0 := by
    rw [← initPull_lowerA4 hMA]; exact hA_low m
  let zHH (m : Fin 5) : FractionRing (MvPolynomial (Fin 25) K) :=
    (-aeval (xLow m) (n01B15 Q)) / aeval (xLow m) (n01A15 Q)
  have hzHH_eq (m : Fin 5) :
      (-initPull (K := K) yHH (lowerB4 (polyFn Q) m)) / initPull (K := K) yHH (lowerA4 (polyFn Q) m) =
        zHH m := by
    rw [initPull_lowerA4 hMA, initPull_lowerB4 hMA]
  have hz2_toFrac : toFracHom σHH z2L = zHH 2 := by
    rw [toFracHom_mkLocal, map_neg, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
    have hfn : (fun r : Fin 15 ↦ Xfrac (K := K) (low2Idx r)) = xLow 2 := by
      funext r; simp only [xLow, low2Idx]
      exact (hyHH_lt25 (low26Col 2 r) (by fin_cases r <;> decide)).symm
    rw [hfn]
  have hlow1Args_toFrac : (fun r ↦ toFracHom σHH (low1ArgsL r)) = update (xLow 1) 11 (zHH 2) := by
    funext r
    by_cases hr : r = 11
    · subst hr; simp [low1ArgsL, hz2_toFrac]
    · simp only [low1ArgsL, hr, ↓reduceDIte, Function.update_of_ne hr, xLow, toFracHom_algebraMap]
      exact (hyHH_lt25 (low26Col 1 r) (by fin_cases r <;> first | exact (hr rfl).elim | decide)).symm
  have hden1_ne : aeval (update (xLow 1) 11 (zHH 2)) (revRootDen Q 11) ≠ 0 := by
    have hto : toFracHom σHH (aeval low1ArgsL (revRootDen Q 11)) =
        aeval (update (xLow 1) 11 (zHH 2)) (revRootDen Q 11) := by
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun f ↦ aeval (R := K) f (revRootDen Q 11)) hlow1Args_toFrac
    rw [← hto]; exact toFracHom_ne_zero_of_specHom_ne_zero σHH hden1_spec
  have hz1_eq_z2 : zHH 1 = zHH 2 := by
    have hy25 : yHH 25 = aeval (update (xLow 1) 11 (zHH 2)) (revRootNum Q 11) /
        aeval (update (xLow 1) 11 (zHH 2)) (revRootDen Q 11) := by
      simp only [yHH, yHHL, show ¬ ((25 : Fin 26).1 < 25) by omega, ↓reduceDIte, y234L, toFracHom_divLocal]
      have ha (P : MvPolynomial (Fin 15) K) :
          toFracHom σHH (aeval low1ArgsL P) = aeval (update (xLow 1) 11 (zHH 2)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        exact congrArg (fun f ↦ aeval (R := K) f P) hlow1Args_toFrac
      rw [ha, ha]
    have hlin := revRoot_linear_eq hMA 11 (xLow 1) (zHH 2) hden1_ne
    dsimp only at hlin
    have hupd : update (xLow 1) 11 (aeval (update (xLow 1) 11 (zHH 2)) (revRootNum Q 11) /
        aeval (update (xLow 1) 11 (zHH 2)) (revRootDen Q 11)) = xLow 1 := by
      rw [← hy25]; funext r
      by_cases hr : r = 11
      · subst hr; simp [xLow, show low26Col 1 11 = 25 by decide]
      · simp [Function.update_of_ne hr]
    rw [hupd] at hlin
    exact div_eq_of_eq_mul (hAm_15 1) (by linear_combination -hlin)
  -- Step 3: Dominance of all 5 lower faces on `HH` (hence `evalTauDeriv Q r (xLow m) ≠ 0` for all `m, r`)!
  have htau_ne_of_indep (m : Fin 5) (hind : ∀ F : MvPolynomial (Fin 15) K, aeval (xLow m) F = 0 → F = 0)
      (r : Fin 15) : evalTauDeriv Q r (xLow m) ≠ 0 := by
    have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
    exact evalRatDeriv_ne_zero_of_algIndep (n01A15_ne_zero hMA ht) (xLow m) hind r
      (fracDeriv_n01Tau_ne_zero hMA hI hFull r)
  have hind_low_free (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
      ∀ F : MvPolynomial (Fin 15) K, aeval (xLow m) F = 0 → F = 0 := by
    intro F hF
    let f : Fin 15 → Fin 25 := fun r ↦ ⟨(low26Col m r).1, low26Col_lt25_free m hm r⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ h ↦
      low26Col_inj_b1 m (Fin.ext (congrArg (Fin.val : Fin 25 → ℕ) h))
    have hx : xLow m = fun r ↦ Xfrac (K := K) (f r) := by
      funext r; exact hyHH_lt25 (low26Col m r) (low26Col_lt25_free m hm r)
    rw [hx, ← algebraMap_rename_eq_aeval] at hF
    exact rename_injective f hf_inj (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm))
  have ht2 := htau_ne_of_indep 2 (hind_low_free 2 (Or.inl rfl))
  have ht3 := htau_ne_of_indep 3 (hind_low_free 3 (Or.inr (Or.inl rfl)))
  have ht4 := htau_ne_of_indep 4 (hind_low_free 4 (Or.inr (Or.inr rfl)))
  -- Compute `fracDeriv 17 (zHH 2) = t_{2, l3} ≠ 0` and `fracDeriv 17 (yHH 25) ≠ 0`!
  have hfd_free (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (v : Fin 25) :
      fracDeriv v (zHH m) = ∑ r : Fin 15, evalTauDeriv Q r (xLow m) *
        (if (low26Col m r).1 = v.1 then 1 else 0) := by
    rw [fracDeriv_tau_aeval Q (xLow m) (hAm_15 m) v]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlt : (low26Col m r).1 < 25 := low26Col_lt25_free m hm r
    rw [show xLow m r = Xfrac (K := K) ⟨(low26Col m r).1, hlt⟩ from hyHH_lt25 _ hlt,
      Xfrac, fracDeriv_algebraMap, pderiv_X]
    by_cases he : (low26Col m r).1 = v.1
    · rw [show (⟨(low26Col m r).1, hlt⟩ : Fin 25) = v from Fin.ext he]; simp [he]
    · rw [Pi.single_eq_of_ne (fun h ↦ he (congrArg Fin.val h)), map_zero]; simp [he]
  have hfd_free_single (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (r0 : Fin 15) (v : Fin 25)
      (hv : (low26Col m r0).1 = v.1) :
      fracDeriv v (zHH m) = evalTauDeriv Q r0 (xLow m) := by
    rw [hfd_free m hm v, Finset.sum_eq_single r0]
    · simp [hv]
    · intro r _ hr
      have hne : (low26Col m r).1 ≠ v.1 := by
        rw [← hv]; intro h
        exact hr (low26Col_inj_b1 m (Fin.ext h))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hfd_free_zero (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (v : Fin 25)
      (hv : ∀ r : Fin 15, (low26Col m r).1 ≠ v.1) :
      fracDeriv v (zHH m) = 0 := by
    rw [hfd_free m hm v]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hv r]
  have hfd17_z2 : fracDeriv (17 : Fin 25) (zHH 2) = evalTauDeriv Q 14 (xLow 2) :=
    hfd_free_single 2 (Or.inl rfl) 14 17 (by decide)
  have hlin1 : aeval (xLow 1) (n01A15 Q) * zHH 2 + aeval (xLow 1) (n01B15 Q) = 0 := by
    rw [← hz1_eq_z2]; simp only [zHH]; field_simp [hAm_15 1]; ring
  have hfd_y25_eq (v : Fin 25) :
      evalTauDeriv Q 11 (xLow 1) * fracDeriv v (yHH 25) =
        fracDeriv v (zHH 2) - ∑ r ∈ Finset.univ.erase (11 : Fin 15),
          evalTauDeriv Q r (xLow 1) * (if (low26Col 1 r).1 = v.1 then 1 else 0) := by
    have hsum := evalTauDeriv_mul_fracDeriv_of_linear Q (xLow 1) (zHH 2) (hAm_15 1) hlin1 v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (11 : Fin 15))] at hsum
    have h11 : xLow 1 11 = yHH 25 := by simp [xLow, show low26Col 1 11 = 25 by decide]
    have her : ∑ r ∈ Finset.univ.erase (11 : Fin 15), evalTauDeriv Q r (xLow 1) * fracDeriv v (xLow 1 r) =
        ∑ r ∈ Finset.univ.erase (11 : Fin 15), evalTauDeriv Q r (xLow 1) *
          (if (low26Col 1 r).1 = v.1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr11 : r ≠ 11 := (Finset.mem_erase.mp hr).1
      have hlt : (low26Col 1 r).1 < 25 := by fin_cases r <;> first | exact (hr11 rfl).elim | decide
      rw [show xLow 1 r = Xfrac (K := K) ⟨(low26Col 1 r).1, hlt⟩ from hyHH_lt25 _ hlt,
        Xfrac, fracDeriv_algebraMap, pderiv_X]
      by_cases he : (low26Col 1 r).1 = v.1
      · rw [show (⟨(low26Col 1 r).1, hlt⟩ : Fin 25) = v from Fin.ext he]; simp [he]
      · rw [Pi.single_eq_of_ne (fun h ↦ he (congrArg Fin.val h)), map_zero]; simp [he]
    rw [h11, her] at hsum
    linear_combination hsum
  have h17_y25 : evalTauDeriv Q 11 (xLow 1) * fracDeriv (17 : Fin 25) (yHH 25) = evalTauDeriv Q 14 (xLow 2) := by
    rw [hfd_y25_eq 17, hfd17_z2]
    have h0 : ∑ r ∈ Finset.univ.erase (11 : Fin 15),
        evalTauDeriv Q r (xLow 1) * (if (low26Col 1 r).1 = (17 : Fin 25).1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have : (low26Col 1 r).1 ≠ 17 := by fin_cases r <;> decide
        simp [this]
    rw [h0, sub_zero]
  have ht1_11 : evalTauDeriv Q 11 (xLow 1) ≠ 0 :=
    left_ne_zero_of_mul (h17_y25.symm ▸ ht2 14)
  have hfd17_y25 : fracDeriv (17 : Fin 25) (yHH 25) ≠ 0 :=
    right_ne_zero_of_mul (h17_y25.symm ▸ ht2 14)
  have hind_low_01 (m : Fin 5) (hm : m = 0 ∨ m = 1) :
      ∀ F : MvPolynomial (Fin 15) K, aeval (xLow m) F = 0 → F = 0 := by
    let cols : Fin 15 → Fin 25 := if m = 0 then hhLow0Cols else hhLow1Cols
    have hcols_inj : Function.Injective cols := by
      rcases hm with rfl | rfl
      · simpa only [cols, ↓reduceIte] using hhLow0Cols_inj
      · simpa only [cols, show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte] using hhLow1Cols_inj
    have hmatch (i : Fin 15) (hi : i.1 < 14) : xLow m (hhPerm01 i) = Xfrac (K := K) (cols i) := by
      have hlt25 : (low26Col m (hhPerm01 i)).1 < 25 :=
        low26Col_lt25_01 m hm (hhPerm01 i) (by fin_cases i <;> first | decide | simp at hi)
      have heq : (low26Col m (hhPerm01 i)).1 = (cols i).1 := by
        rcases hm with rfl | rfl
        · simpa only [cols, ↓reduceIte] using hhLow0Cols_match i hi
        · simpa only [cols, show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte] using hhLow1Cols_match i hi
      rw [show xLow m (hhPerm01 i) = Xfrac (K := K) ⟨(low26Col m (hhPerm01 i)).1, hlt25⟩ from hyHH_lt25 _ hlt25]
      exact congrArg (fun j ↦ Xfrac (K := K) j) (Fin.ext heq)
    let J : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 25) K)) :=
      Matrix.of fun i j ↦ fracDeriv (cols j) (xLow m (hhPerm01 i))
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hi14 : i.1 < 14 := by have := j.isLt; omega
      simp only [J, Matrix.of_apply, hmatch i hi14, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
    have hdet : J.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi14 : i.1 < 14
      · simp [J, hmatch i hi14, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · have hi : i = 14 := by ext; omega
        subst hi
        have h11 : low26Col m (hhPerm01 14) = 25 := by rcases hm with rfl | rfl <;> decide
        have hc14 : cols 14 = 17 := by rcases hm with rfl | rfl <;> rfl
        simpa [J, hc14, xLow, h11] using hfd17_y25
    intro F hF
    let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective hhPerm01 ((Finite.injective_iff_bijective).mp hhPerm01_inj)
    have hF' : aeval (xLow m ∘ hhPerm01) (rename e15.symm F) = 0 := by
      rw [aeval_rename]
      have hcomp : (xLow m ∘ hhPerm01) ∘ e15.symm = xLow m :=
        funext fun r ↦ congrArg (xLow m) (e15.apply_symm_apply r)
      rw [hcomp]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (xLow m ∘ hhPerm01) cols hdet _ hF'
    exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)
  have ht0 := htau_ne_of_indep 0 (hind_low_01 0 (Or.inl rfl))
  have ht1 := htau_ne_of_indep 1 (hind_low_01 1 (Or.inr rfl))
  -- Step 4: `Ψ₀|HH` rank 14 onto `{l₀ = l₁}` ⇒ `A₁₅(Ψ₀|HH) ≠ 0`, `SF3(Ψ₀) ≠ 0`, `SH(Ψ₀) ≠ 0`, `tau(Ψ₀) = F2(y012, z₁)`!
  let psi0 := upperFaceCoord (K := K) Q yHH 0
  have hpsi0_14_indep : ∀ F : MvPolynomial (Fin 14) K,
      aeval (fun i : Fin 14 ↦ psi0 ((11 : Fin 15).succAbove i)) F = 0 → F = 0 := by
    let u0 : Fin 14 → FractionRing (MvPolynomial (Fin 25) K) := fun i ↦ psi0 ((11 : Fin 15).succAbove i)
    have hu0_dir (i : Fin 14) (hi : i.1 < 11) : u0 i = Xfrac (K := K) (hhCols0 i) := by
      have hsa : ((11 : Fin 15).succAbove i).1 = i.1 := by simp [Fin.succAbove, Fin.lt_def, hi]
      have hlt25 : (upper26Direct 0 ⟨i.1, hi⟩).1 < 25 := by
        rw [hhCols0_direct i hi]; exact (hhCols0 i).isLt
      simp only [u0, psi0, upperFaceCoord, hsa, hi, ↓reduceDIte]
      rw [hyHH_lt25 _ hlt25]
      exact congrArg (fun j ↦ Xfrac (K := K) j) (Fin.ext (hhCols0_direct i hi))
    let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 25) K)) :=
      Matrix.of fun i j ↦ fracDeriv (hhCols0 j) (u0 i)
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      by_cases hi : i.1 < 11
      · simp only [J, Matrix.of_apply, hu0_dir i hi, Xfrac, fracDeriv_algebraMap, pderiv_X]
        rw [Pi.single_eq_of_ne (hhCols0_inj.ne (ne_of_lt hlt)), map_zero]
      · have hic : i = 11 ∨ i = 12 := by have := j.isLt; omega
        rcases hic with rfl | rfl
        · have hu : u0 11 = zHH 2 := by
            simp only [u0, psi0, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 11).1 < 11) by decide,
              ↓reduceDIte]
            exact hzHH_eq 2
          rw [show J 11 j = fracDeriv (hhCols0 j) (u0 11) from rfl, hu]
          exact hfd_free_zero 2 (Or.inl rfl) (hhCols0 j) (hhCols0_upper_zero.1 j hlt)
        · have hu : u0 12 = zHH 3 := by
            simp only [u0, psi0, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 12).1 < 11) by decide,
              ↓reduceDIte]
            exact hzHH_eq 3
          rw [show J 12 j = fracDeriv (hhCols0 j) (u0 12) from rfl, hu]
          exact hfd_free_zero 3 (Or.inr (Or.inl rfl)) (hhCols0 j) (hhCols0_upper_zero.2 j hlt)
    have hdet : J.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi : i.1 < 11
      · simp [J, hu0_dir i hi, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · have hic : i = 11 ∨ i = 12 ∨ i = 13 := by omega
        rcases hic with rfl | rfl | rfl
        · have hu : u0 11 = zHH 2 := by
            simp only [u0, psi0, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 11).1 < 11) by decide,
              ↓reduceDIte]
            exact hzHH_eq 2
          rw [show J 11 11 = fracDeriv (24 : Fin 25) (u0 11) from rfl, hu,
            hfd_free_single 2 (Or.inl rfl) 11 24 (by decide)]
          exact ht2 11
        · have hu : u0 12 = zHH 3 := by
            simp only [u0, psi0, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 12).1 < 11) by decide,
              ↓reduceDIte]
            exact hzHH_eq 3
          rw [show J 12 12 = fracDeriv (23 : Fin 25) (u0 12) from rfl, hu,
            hfd_free_single 3 (Or.inr (Or.inl rfl)) 11 23 (by decide)]
          exact ht3 11
        · have hu : u0 13 = zHH 4 := by
            simp only [u0, psi0, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 13).1 < 11) by decide,
              ↓reduceDIte]
            exact hzHH_eq 4
          rw [show J 13 13 = fracDeriv (22 : Fin 25) (u0 13) from rfl, hu,
            hfd_free_single 4 (Or.inr (Or.inr rfl)) 11 22 (by decide)]
          exact ht4 11
    exact algIndep_of_jacobian_det_ne_zero u0 hhCols0 hdet
  have hpsi0_eq11_12 : psi0 11 = psi0 12 := by
    have h11 : psi0 11 = zHH 1 := by
      simp only [psi0, upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact hzHH_eq 1
    have h12 : psi0 12 = zHH 2 := by
      simp only [psi0, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact hzHH_eq 2
    rw [h11, h12, hz1_eq_z2]
  have hA_psi0 : aeval psi0 (n01A15 Q) ≠ 0 := by
    let f_l0l1 : Fin 15 → Fin 14 := fun r ↦
      if hr : r.1 < 11 then ⟨r.1, by omega⟩
      else if r.1 = 11 then 11
      else ⟨r.1 - 1, by omega⟩
    have hcomp : psi0 = (fun i : Fin 14 ↦ psi0 ((11 : Fin 15).succAbove i)) ∘ f_l0l1 := by
      funext r
      by_cases hr : r = 11
      · subst hr; exact hpsi0_eq11_12
      · exact congrArg psi0 (by fin_cases r <;> first | exact (hr rfl).elim | decide)
    intro h0
    rw [hcomp, ← aeval_rename] at h0
    have hr0 := hpsi0_14_indep _ h0
    have hev := congrArg (MvPolynomial.eval (layered14 x)) hr0
    rw [eval_rename, map_zero] at hev
    have hpt : layered14 x ∘ f_l0l1 = fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r) := by
      funext r; fin_cases r <;> simp [layered14, f_l0l1, baseInit26_eq_wt] <;> rfl
    rw [hpt, eval_eq_aeval_b1, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA] at hev
    exact hA hev
  have hSH_psi0 : aeval ![psi0 1, psi0 2, psi0 10, psi0 12] SH ≠ 0 := by
    intro h0
    have hren : aeval ![psi0 1, psi0 2, psi0 10, psi0 12] SH =
        aeval (fun i : Fin 14 ↦ psi0 ((11 : Fin 15).succAbove i)) (rename surv4In14 SH) := by
      rw [aeval_rename]
      exact congrArg (fun f ↦ aeval (R := K) f SH) (by funext i; fin_cases i <;> rfl)
    rw [hren] at h0
    exact hSH_ne (rename_injective surv4In14 (by decide) ((hpsi0_14_indep _ h0).trans (map_zero _).symm))
  have hSF3_psi0 : aeval ![psi0 1, psi0 10, psi0 12] SF3 ≠ 0 := by
    intro h0
    have hren : aeval ![psi0 1, psi0 10, psi0 12] SF3 =
        aeval (fun i : Fin 14 ↦ psi0 ((11 : Fin 15).succAbove i)) (rename f3In14 SF3) := by
      rw [aeval_rename]
      exact congrArg (fun f ↦ aeval (R := K) f SF3) (by funext i; fin_cases i <;> rfl)
    rw [hren] at h0
    exact hSF3_ne (rename_injective f3In14 (by decide) ((hpsi0_14_indep _ h0).trans (map_zero _).symm))
  have hSF2_psi0 : aeval ![psi0 10, psi0 12] SF2 ≠ 0 := by
    intro h0
    have hSF2_ne : SF2 ≠ 0 := fun hz ↦ hSF2_eval (by rw [hz, map_zero])
    have hren : aeval ![psi0 10, psi0 12] SF2 =
        aeval (fun i : Fin 14 ↦ psi0 ((11 : Fin 15).succAbove i)) (rename ![10, 11] SF2) := by
      rw [aeval_rename]
      exact congrArg (fun f ↦ aeval (R := K) f SF2) (by funext i; fin_cases i <;> rfl)
    rw [hren] at h0
    exact hSF2_ne (rename_injective (![10, 11] : Fin 2 → Fin 14) (by decide)
      ((hpsi0_14_indep _ h0).trans (map_zero _).symm))
  have htau_psi0 : (-aeval psi0 (n01B15 Q)) / aeval psi0 (n01A15 Q) =
      aeval ![Xfrac (K := K) (16 : Fin 25), zHH 2] RF2 /
      aeval ![Xfrac (K := K) (16 : Fin 25), zHH 2] SF2 := by
    have hl0 : psi0 11 = evalH RH SH (psi0 1) (psi0 2) (psi0 10) (psi0 12) := by
      rw [hpsi0_eq11_12, evalH, hRH_eq, map_mul, aeval_X, mul_div_cancel_right₀ _ hSH_psi0]; rfl
    have hlin := hstar_linear_eq hMA hcross4_14 psi0 hSH_psi0 hSF3_psi0 hl0
    have htau : (-aeval psi0 (n01B15 Q)) / aeval psi0 (n01A15 Q) =
        evalF3 RF3 SF3 (psi0 1) (psi0 10) (psi0 12) := by
      rw [div_eq_iff hA_psi0]; linear_combination -hlin
    rw [htau, evalF3]
    have h10 : psi0 10 = Xfrac (K := K) (16 : Fin 25) := by
      simp only [psi0, upperFaceCoord, show (10 : Fin 15).1 < 11 by decide, ↓reduceDIte]
      exact hyHH_lt25 16 (by decide)
    have h12 : psi0 12 = zHH 2 := by
      simp only [psi0, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact hzHH_eq 2
    have h23 := congrArg (aeval ![psi0 1, psi0 10, psi0 12]) hcross23
    have hren2 (P : MvPolynomial (Fin 2) K) :
        aeval ![psi0 1, psi0 10, psi0 12] (rename Fin.succ P) = aeval ![psi0 10, psi0 12] P := by
      rw [aeval_rename]
      exact congrArg (fun f ↦ aeval (R := K) f P) (by funext i; fin_cases i <;> rfl)
    rw [map_mul, map_mul, hren2 SF2, hren2 RF2] at h23
    rw [← h10, ← h12, div_eq_div_iff hSF3_psi0 hSF2_psi0]
    exact h23
  -- Step 5: Strictly lower-triangular `15×15` Jacobian of `(Ψ₄_14, y012)` on `HH`!
  -- Also extracts `Ψ₄_14` rank 14 ⇒ `A₁₅(Ψ₄|HH) ≠ 0`, then transfers `tau(Ψ₄) = F2(y012, z₂)` to `K(15)`!
  let psi4 := upperFaceCoord (K := K) Q yHH 4
  have hpsi4_12 : psi4 12 = zHH 2 := by
    simp only [psi4, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
    exact (hzHH_eq 1).trans hz1_eq_z2
  have hpsi4_13 : psi4 13 = zHH 2 := by
    simp only [psi4, upperFaceCoord, show ¬ ((13 : Fin 15).1 < 11) by decide, ↓reduceDIte]
    exact hzHH_eq 2
  have hpsi4_11 : psi4 11 = zHH 0 := by
    simp only [psi4, upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by decide, ↓reduceDIte]
    exact hzHH_eq 0
  have hpsi4_14 : psi4 14 = zHH 3 := by
    simp only [psi4, upperFaceCoord, show ¬ ((14 : Fin 15).1 < 11) by decide, ↓reduceDIte]
    exact hzHH_eq 3
  have hpsi4_5 : psi4 5 = yHH 25 := by
    simp only [psi4, upperFaceCoord, show (5 : Fin 15).1 < 11 by decide, ↓reduceDIte]
    rfl
  -- Define the 15-tuple `w15 : Fin 15 → K(25)` = `Ψ₄` with slot 13 (`z₂`) replaced by `y012 = Xfrac 16`!
  -- Wait: slot 12 IS `z₁ = z₂`, slot 13 was duplicate `z₂`, so putting `y012` at slot 13 gives `Ψ₄_14` at `{r ≠ 13}`!
  let w15 : Fin 15 → FractionRing (MvPolynomial (Fin 25) K) :=
    update psi4 13 (Xfrac (K := K) (16 : Fin 25))
  -- Order rows of `w15` so Jacobian is 100% strictly lower-triangular:
  -- 0..9: 10 free direct slots `![0, 1, 2, 3, 4, 6, 7, 8, 9, 10]`
  -- 10: slot 13 (`y012`) vs col 16
  -- 11: slot 14 (`z₃`)   vs col 6 (`y01`)
  -- 12: slot 12 (`z₂`)   vs col 17 (`y013`)
  -- 13: slot 5  (`y234`) vs col 19 (`y023`)
  -- 14: slot 11 (`z₀`)   vs col 22 (`y123`)
  let permW : Fin 15 → Fin 15 := hhPermW
  let colsW : Fin 15 → Fin 25 := hhColsW
  have hpermW_inj : Function.Injective permW := hhPermW_inj
  have hcolsW_inj : Function.Injective colsW := hhColsW_inj
  have hw15_free11 : ∀ i : Fin 15, i.1 < 11 → w15 (permW i) = Xfrac (K := K) (colsW i) := by
    intro i hi
    by_cases hi10 : i = 10
    · subst hi10; simp [w15, permW, colsW, hhPermW, hhColsW]
    · have hlt10 : i.1 < 10 := by have := Fin.val_ne_of_ne hi10; omega
      have hne13 : permW i ≠ 13 := hhPermW_ne13 i hlt10
      have hlt11 : (permW i).1 < 11 := hhPermW_lt11 i hlt10
      have hlt25 : (upper26Direct 4 ⟨(permW i).1, hlt11⟩).1 < 25 := by
        rw [hhColsW_direct i hlt10]; exact (colsW i).isLt
      simp only [w15, Function.update_of_ne hne13, psi4, upperFaceCoord, hlt11, ↓reduceDIte]
      rw [hyHH_lt25 _ hlt25]
      exact congrArg (fun j ↦ Xfrac (K := K) j) (Fin.ext (hhColsW_direct i hlt10))
  have hfd_y25_zero (v : Fin 25) (hv1 : ∀ r : Fin 15, (low26Col 1 r).1 ≠ v.1)
      (hv2 : ∀ r : Fin 15, (low26Col 2 r).1 ≠ v.1) :
      fracDeriv v (yHH 25) = 0 := by
    have h1 := hfd_y25_eq v
    rw [hfd_free_zero 2 (Or.inl rfl) v hv2] at h1
    have hs0 : ∑ r ∈ Finset.univ.erase (11 : Fin 15),
        evalTauDeriv Q r (xLow 1) * (if (low26Col 1 r).1 = v.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [hv1 r]
    rw [hs0, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left ht1_11
  have hfd19_y25 : fracDeriv (19 : Fin 25) (yHH 25) ≠ 0 := by
    have h1 := hfd_y25_eq 19
    rw [hfd_free_zero 2 (Or.inl rfl) 19 (fun r ↦ by fin_cases r <;> decide)] at h1
    have hs : ∑ r ∈ Finset.univ.erase (11 : Fin 15),
        evalTauDeriv Q r (xLow 1) * (if (low26Col 1 r).1 = (19 : Fin 25).1 then 1 else 0) =
        evalTauDeriv Q 14 (xLow 1) := by
      rw [Finset.sum_eq_single 14]
      · simp [show (low26Col 1 14).1 = (19 : Fin 25).1 by decide]
      · intro r _ hr14
        have hne : (low26Col 1 r).1 ≠ 19 := by
          fin_cases r <;> first | exact (hr14 rfl).elim | decide
        simp [hne]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 14⟩)).elim
    rw [hs, zero_sub] at h1
    intro h0; rw [h0, mul_zero] at h1
    exact ht1 14 (neg_eq_zero.mp h1.symm)
  have hfd22_z0 : fracDeriv (22 : Fin 25) (zHH 0) = evalTauDeriv Q 14 (xLow 0) := by
    rw [fracDeriv_tau_aeval Q (xLow 0) (hAm_15 0) 22, Finset.sum_eq_single 14]
    · have h14 : xLow 0 14 = Xfrac (K := K) (22 : Fin 25) := by
        simp only [xLow, show low26Col 0 14 = 22 by decide]; exact hyHH_lt25 22 (by decide)
      rw [h14, Xfrac, fracDeriv_algebraMap, pderiv_X]; simp
    · intro r _ hr14
      by_cases hr11 : r = 11
      · subst hr11
        have h11 : xLow 0 11 = yHH 25 := by simp [xLow, show low26Col 0 11 = 25 by decide]
        rw [h11, hfd_y25_zero 22 (fun s ↦ by fin_cases s <;> decide) (fun s ↦ by fin_cases s <;> decide), mul_zero]
      · have hlt : (low26Col 0 r).1 < 25 := by fin_cases r <;> first | exact (hr11 rfl).elim | decide
        have hne : (low26Col 0 r).1 ≠ (22 : Fin 25).1 := by
          fin_cases r <;> first | exact (hr14 rfl).elim | decide
        rw [show xLow 0 r = Xfrac (K := K) ⟨(low26Col 0 r).1, hlt⟩ from hyHH_lt25 _ hlt,
          Xfrac, fracDeriv_algebraMap, pderiv_X,
          Pi.single_eq_of_ne (fun h ↦ hne (congrArg Fin.val h)), map_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ 14)).elim
  have hw15_indep : ∀ F : MvPolynomial (Fin 15) K, aeval w15 F = 0 → F = 0 := by
    let JW : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 25) K)) :=
      Matrix.of fun i j ↦ fracDeriv (colsW j) (w15 (permW i))
    have htri : JW.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      by_cases hi11 : i.1 < 11
      · simp only [JW, Matrix.of_apply, hw15_free11 i hi11, Xfrac, fracDeriv_algebraMap, pderiv_X]
        rw [Pi.single_eq_of_ne (hcolsW_inj.ne (ne_of_lt hlt)), map_zero]
      · have hic : i = 11 ∨ i = 12 ∨ i = 13 := by have := j.isLt; omega
        rcases hic with rfl | rfl | rfl
        · have hjc : j = 12 ∨ j = 13 ∨ j = 14 := by omega
          have hw : w15 (permW 11) = zHH 3 := by
            simp only [w15, permW]; exact hpsi4_14
          rw [show JW 11 j = fracDeriv (colsW j) (w15 (permW 11)) from rfl, hw]
          exact hfd_free_zero 3 (Or.inr (Or.inl rfl)) (colsW j) fun r ↦ by
            rcases hjc with rfl | rfl | rfl <;> (fin_cases r <;> decide)
        · have hjc : j = 13 ∨ j = 14 := by omega
          have hw : w15 (permW 12) = zHH 2 := by
            simp only [w15, permW]; exact hpsi4_12
          rw [show JW 12 j = fracDeriv (colsW j) (w15 (permW 12)) from rfl, hw]
          exact hfd_free_zero 2 (Or.inl rfl) (colsW j) fun r ↦ by
            rcases hjc with rfl | rfl <;> (fin_cases r <;> decide)
        · have hj : j = 14 := by ext; omega
          subst hj
          have hw : w15 (permW 13) = yHH 25 := by
            simp only [w15, permW]; exact hpsi4_5
          rw [show JW 13 14 = fracDeriv (22 : Fin 25) (w15 (permW 13)) from rfl, hw]
          exact hfd_y25_zero 22 (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide)
    have hdet : JW.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular JW htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi11 : i.1 < 11
      · simp [JW, hw15_free11 i hi11, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · have hic : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
        rcases hic with rfl | rfl | rfl | rfl
        · have hw : w15 (permW 11) = zHH 3 := by
            simp only [w15, permW]; exact hpsi4_14
          rw [show JW 11 11 = fracDeriv (6 : Fin 25) (w15 (permW 11)) from rfl, hw,
            hfd_free_single 3 (Or.inr (Or.inl rfl)) 10 6 (by decide)]
          exact ht3 10
        · have hw : w15 (permW 12) = zHH 2 := by
            simp only [w15, permW]; exact hpsi4_12
          rw [show JW 12 12 = fracDeriv (17 : Fin 25) (w15 (permW 12)) from rfl, hw, hfd17_z2]
          exact ht2 14
        · have hw : w15 (permW 13) = yHH 25 := by
            simp only [w15, permW]; exact hpsi4_5
          rw [show JW 13 13 = fracDeriv (19 : Fin 25) (w15 (permW 13)) from rfl, hw]
          exact hfd19_y25
        · have hw : w15 (permW 14) = zHH 0 := by
            simp only [w15, permW]; exact hpsi4_11
          rw [show JW 14 14 = fracDeriv (22 : Fin 25) (w15 (permW 14)) from rfl, hw, hfd22_z0]
          exact ht0 14
    intro F hF
    let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective permW ((Finite.injective_iff_bijective).mp hpermW_inj)
    have hF' : aeval (w15 ∘ permW) (rename e15.symm F) = 0 := by
      rw [aeval_rename]
      have hcomp : (w15 ∘ permW) ∘ e15.symm = w15 := funext fun r ↦ congrArg w15 (e15.apply_symm_apply r)
      rw [hcomp]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (w15 ∘ permW) colsW hdet _ hF'
    exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)
  -- Deduce `A₁₅(Ψ₄|HH) ≠ 0`, then lift `tau(Ψ₄) = F2(y012, z₂)` to `K(15)` and contradict `hg0` via `∂_{l₀}`!
  let f_l1l2 : Fin 15 → Fin 15 := update (id : Fin 15 → Fin 15) 13 12
  have hpsi4_eq : psi4 = w15 ∘ f_l1l2 := by
    funext r
    by_cases hr : r = 13
    · subst hr; simp only [Function.comp_apply, f_l1l2, update_self, w15,
        Function.update_of_ne (by decide : (12 : Fin 15) ≠ 13), hpsi4_12, hpsi4_13]
    · simp only [Function.comp_apply, f_l1l2, Function.update_of_ne hr, id_eq, w15]
  have hA_l1l2_ne : rename f_l1l2 (n01A15 Q) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r))) h0
    rw [eval_rename, map_zero] at hev
    have hpt : (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) ∘ f_l1l2 =
        fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r) := by
      funext r; fin_cases r <;> (simp [f_l1l2, baseInit26_eq_wt]; try rfl)
    rw [hpt, eval_eq_aeval_b1, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA] at hev
    exact hA hev
  have hA_psi4 : aeval psi4 (n01A15 Q) ≠ 0 := by
    rw [hpsi4_eq, ← aeval_rename]; intro h0; exact hA_l1l2_ne (hw15_indep _ h0)
  have htau_eq : (-aeval psi4 (n01B15 Q)) / aeval psi4 (n01A15 Q) =
      aeval ![Xfrac (K := K) (16 : Fin 25), zHH 2] RF2 /
      aeval ![Xfrac (K := K) (16 : Fin 25), zHH 2] SF2 :=
    (upperTau_eq_of_consistent hMA hfacA hfacB yHH 4 0 hA_low hA_psi4 hA_psi0).trans htau_psi0
  -- Lift `K(15) →ₐ[K] K(25)` along `w15`!
  let embW := liftAlgHomOfAlgIndep w15 hw15_indep
  have htau_K15 :
      algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
          (-rename f_l1l2 (n01B15 Q)) /
        algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
          (rename f_l1l2 (n01A15 Q)) =
      algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
          (rename ![13, 12] RF2) /
        algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
          (rename ![13, 12] SF2) := by
    apply embW.toRingHom.injective
    change embW _ = embW _
    rw [map_div₀, map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
      liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap, map_neg,
      aeval_rename, aeval_rename, aeval_rename, aeval_rename, ← hpsi4_eq]
    have hfn : w15 ∘ (![13, 12] : Fin 2 → Fin 15) = ![Xfrac (K := K) (16 : Fin 25), zHH 2] := by
      funext i; fin_cases i
      · simp [w15]
      · simp [w15, hpsi4_12]
    rw [hfn]; exact htau_eq
  -- Take `fracDeriv 11` (`∂_{l₀}`!) of BOTH sides in `K(15)` → RHS = 0, LHS evaluates to `normG Q x 0 ≠ 0`!
  have hd11 := congrArg (fracDeriv (11 : Fin 15)) htau_K15
  have hSF2_ne : SF2 ≠ 0 := fun h0 ↦ hSF2_eval (by rw [h0, map_zero])
  have hSF2_15_ne : rename (![13, 12] : Fin 2 → Fin 15) SF2 ≠ 0 := fun h0 ↦
    hSF2_ne (rename_injective (![13, 12] : Fin 2 → Fin 15) (by decide) (h0.trans (map_zero _).symm))
  rw [fracDeriv_rename_frac_eq_zero_of_notMem (![13, 12] : Fin 2 → Fin 15) hSF2_15_ne 11
    (fun i ↦ by fin_cases i <;> decide)] at hd11
  have hmA : algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
      (rename f_l1l2 (n01A15 Q)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hA_l1l2_ne)
  rw [fracDeriv_div_field 11 _ _ hmA, fracDeriv_algebraMap, fracDeriv_algebraMap, div_eq_zero_iff] at hd11
  have hnum0 := hd11.resolve_right (pow_ne_zero 2 hmA)
  rw [← map_mul, ← map_mul, ← map_sub] at hnum0
  have hpoly0 : pderiv 11 (-rename f_l1l2 (n01B15 Q)) * rename f_l1l2 (n01A15 Q) -
      (-rename f_l1l2 (n01B15 Q)) * pderiv 11 (rename f_l1l2 (n01A15 Q)) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 15) K) _ (hnum0.trans (map_zero _).symm)
  -- Since `f_l1l2` fixes `11` uniquely (`f_l1l2 r = 11 ↔ r = 11`), `pderiv 11 (rename f_l1l2 P) = rename f_l1l2 (pderiv 11 P)`!
  have hpd11 (P : MvPolynomial (Fin 15) K) :
      pderiv (11 : Fin 15) (rename f_l1l2 P) = rename f_l1l2 (pderiv 11 P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      rw [map_mul, rename_X, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ih, pderiv_X, pderiv_X]
      by_cases hj : j = 11
      · subst hj; simp [f_l1l2]
      · have hfj : f_l1l2 j ≠ 11 := by fin_cases j <;> first | exact (hj rfl).elim | decide
        simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hfj]
  rw [map_neg, hpd11 (n01B15 Q), hpd11 (n01A15 Q)] at hpoly0
  -- Evaluate `hpoly0` at `pt0 := fun r ↦ baseInit26 x (low26Col 0 r)`!
  let pt0 : Fin 15 → K := fun r ↦ baseInit26 x (low26Col 0 r)
  have hpt0_comp : pt0 ∘ f_l1l2 = pt0 := by
    funext r; fin_cases r <;> (simp [pt0, f_l1l2, baseInit26_eq_wt]; try rfl)
  have hev := congrArg (MvPolynomial.eval pt0) hpoly0
  simp only [map_sub, map_mul, map_neg, eval_rename, hpt0_comp, map_zero] at hev
  have hA_pt0 : eval pt0 (n01A15 Q) = eval x (allDegA Q) := by
    rw [eval_eq_aeval_b1, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA]
  have hB_pt0 : eval pt0 (n01B15 Q) = eval x (allDegA Q) * -x4Val Q x := by
    rw [eval_eq_aeval_b1, ← initPull_lowerB4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerB4 hMA x 0,
      hB_eq_x4]
    ring
  have hden_pt0 : eval pt0 (pderiv 11 (n01A15 Q)) * x4Val Q x + eval pt0 (pderiv 11 (n01B15 Q)) =
      -eval x (allDegA Q) * normG Q x 0 := by
    have hd := eval_revRootDen11_layered hMA hA (0 : Fin 5)
    rw [revRootDen, map_add, map_mul, eval_X, update_self] at hd
    have hdrop (P : MvPolynomial (Fin 15) K) (h0 : P.degreeOf 11 = 0) :
        eval (update pt0 11 (x4Val Q x)) P = eval pt0 P :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) h0 fun r hr ↦ Function.update_of_ne hr _ _
    rw [hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 11)),
      hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA 11))] at hd
    exact hd
  rw [hA_pt0, hB_pt0] at hev
  have hprod : eval x (allDegA Q) * (eval x (allDegA Q) * normG Q x 0) = 0 := by
    linear_combination hev + eval x (allDegA Q) * hden_pt0
  exact mul_ne_zero hA (mul_ne_zero hA hg0) hprod

end CaseIIb1

#print axioms eq_zero_of_derivation_ratio_zero
#print axioms hstar_linear_eq
#print axioms exists_H4_of_rank0
#print axioms false_of_caseIIb_Fs0_eq_zero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

