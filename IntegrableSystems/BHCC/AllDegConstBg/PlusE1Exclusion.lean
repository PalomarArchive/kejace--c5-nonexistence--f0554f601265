module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusDefs
public import IntegrableSystems.BHCC.AllMinusAllDeg.E1Exclusion
public import IntegrableSystems.BHCC.Spec
public import IntegrableSystems.BHCC.AffineCubeConjugacy

/-!
# E1-edge exclusion for `mobiusTransform t (QPlus κ)` and BHCC consequence

Proves:
- exact edge-pairing identity
  `eval f (mobiusTransform t (QPlus κ)) = eval f (pairHPlus t κ) * eval (fun w ↦ (pairPhiPlus t κ).eval ...) (QPlus3 κ)`
  using `AllMinusAllDeg.QuadExt K κ` uniformly (including `κ = 0`), with edge potential
  `φ⁺(a, b) = (a + b + 2 t a b) / (1 + t (a + b) + (t² + κ) a b)`;
- `potentialLift_mobius_QPlus` and `not_e1Edge_of_mobius_QPlus`;
- `not_isBHCCPoly_of_allplus_constantRoot_of_classification`: conditional on the all-degree
  all-plus classification, no `IsBHCCPoly` polynomial over an algebraically closed
  characteristic-zero field has a constant root with constant nonzero gradient.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Edge-pairing identity via `QuadExt K κ` -/

/-- All-plus edge pairing denominator `Δ⁺(a, b) = 1 + t (a + b) + (t² + κ) a b`. -/
def pairDeltaPlus {K : Type*} [CommRing K] (t κ a b : K) : K :=
  1 + t * (a + b) + (t ^ 2 + κ) * a * b

/-- All-plus edge potential `φ⁺(a, b) = (a + b + 2 t a b) / Δ⁺(a, b)` along direction 0. -/
noncomputable def pairPhiPlus {K : Type*} [Field K] (t κ : K) : RatFun2 K :=
  ⟨X 0 + X 1 + C (2 * t) * X 0 * X 1,
   1 + C t * (X 0 + X 1) + C (t ^ 2 + κ) * X 0 * X 1⟩

/-- Product of the eight edge denominators `h⁺(X) = ∏_{w ∈ {0,1}³} Δ⁺(X_{0w}, X_{1w})`. -/
noncomputable def pairHPlus {K : Type*} [CommRing K] (t κ : K) : MvPolynomial (Cube.Vertex 4) K :=
  ∏ w : Cube.Vertex 3,
    (1 + C t * (X (Fin.insertNth 0 false w) + X (Fin.insertNth 0 true w)) +
      C (t ^ 2 + κ) * X (Fin.insertNth 0 false w) * X (Fin.insertNth 0 true w))

theorem eval_pairHPlus {K : Type*} [CommRing K] (t κ : K) (f : Cube.Vertex 4 → K) :
    eval f (pairHPlus t κ) =
      ∏ w : Cube.Vertex 3, pairDeltaPlus t κ (f (Fin.insertNth 0 false w))
        (f (Fin.insertNth 0 true w)) := by
  simp [pairHPlus, pairDeltaPlus, map_prod]

theorem eval_pairHPlus_zero {K : Type*} [CommRing K] (t κ : K) :
    eval 0 (pairHPlus t κ) = 1 := by
  rw [eval_pairHPlus]
  simp [pairDeltaPlus]

private theorem coeff_QPlus_sqExp {R : Type*} [CommRing R] (κ : R) (S : Finset (Cube.Vertex 4)) :
    (QPlus κ).coeff (sqExp S) =
      if S.card % 2 = 1 then κ ^ (S.card / 2) else 0 := by
  classical
  simp only [QPlus, coeff_sum, coeff_C_mul]
  have hterm : ∀ r ∈ Finset.range 8,
      κ ^ r * (elemSym (n := 4) (R := R) (2 * r + 1)).coeff (sqExp S) =
      if S.card = 2 * r + 1 then κ ^ r else 0 := by
    intro r _
    rw [coeff_elemSym_sqExp]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  have hle : S.card ≤ 16 := by
    calc S.card ≤ Fintype.card (Cube.Vertex 4) := Finset.card_le_univ S
      _ = 16 := by decide
  by_cases hodd : S.card % 2 = 1
  · rw [ite_eq_left hodd]
    have hr : S.card / 2 ∈ Finset.range 8 := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (S.card / 2)]
    · rw [ite_eq_left (by omega)]
    · intro r _ hne; rw [ite_eq_right (by omega)]
    · intro h; exact absurd hr h
  · rw [ite_eq_right hodd]
    refine Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right (by omega)]

private theorem eval_mobiusTransform_QPlus_eq_prod_snd {R : Type*} [CommRing R] (t κ : R)
    (f : Cube.Vertex 4 → R) :
    eval f (mobiusTransform t (QPlus κ)) =
      (∏ v : Cube.Vertex 4,
        (1 + (QuadExt.ofR (κ := κ) t + QuadExt.s) * QuadExt.ofR (f v))).snd := by
  classical
  have hprod :
      (∏ v : Cube.Vertex 4,
        ((1 : QuadExt R κ) + (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f v))) =
      ∑ S : Finset (Cube.Vertex 4),
        (QuadExt.s (κ := κ)) ^ S.card *
          QuadExt.ofR ((∏ v ∈ S, f v) * ∏ v ∈ Sᶜ, (1 + t * f v)) := by
    have hsplit : ∀ v : Cube.Vertex 4,
        ((1 : QuadExt R κ) + (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f v)) =
          QuadExt.s * QuadExt.ofR (f v) + QuadExt.ofR (1 + t * f v) := by
      intro v; apply QuadExt.ext <;> simp
    rw [Finset.prod_congr rfl fun v _ ↦ hsplit v, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcompl : Finset.univ \ S = Sᶜ := by ext v; simp
    rw [hcompl, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
      mul_assoc, ← map_mul]
  rw [hprod, QuadExt.sum_snd]
  conv_lhs =>
    simp only [mobiusTransform, map_sum, map_mul, eval_C, map_prod, eval_X, map_add, map_one]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeff_QPlus_sqExp]
  by_cases hodd : S.card % 2 = 1
  · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
    rw [ite_eq_left hodd]
    conv_rhs => rw [hcard, QuadExt.s_pow_odd]
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add]
    ring
  · have hcard : S.card = 2 * (S.card / 2) := by omega
    rw [ite_eq_right hodd, zero_mul, zero_mul]
    conv_rhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]

private theorem prod_one_add_s_snd_QPlus3 {R : Type*} [CommRing R] (κ : R)
    (z : Cube.Vertex 3 → R) :
    (∏ w : Cube.Vertex 3, (1 + QuadExt.s (κ := κ) * QuadExt.ofR (z w))).snd =
      eval z (QPlus3 κ) := by
  classical
  have hprod :
      (∏ w : Cube.Vertex 3, ((1 : QuadExt R κ) + QuadExt.s * QuadExt.ofR (z w))) =
      ∑ S : Finset (Cube.Vertex 3),
        (QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ w ∈ S, z w) := by
    have hcomm : ∀ w : Cube.Vertex 3,
        ((1 : QuadExt R κ) + QuadExt.s * QuadExt.ofR (z w)) =
          QuadExt.s * QuadExt.ofR (z w) + 1 := fun w ↦ add_comm _ _
    rw [Finset.prod_congr rfl fun w _ ↦ hcomm w, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [hprod, QuadExt.sum_snd]
  have hterm : ∀ S : Finset (Cube.Vertex 3),
      ((QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ w ∈ S, z w)).snd =
        if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ w ∈ S, z w else 0 := by
    intro S
    by_cases hodd : S.card % 2 = 1
    · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
      rw [ite_eq_left hodd]
      conv_lhs => rw [hcard, QuadExt.s_pow_odd]
      simp only [QuadExt.mul_snd, QuadExt.mul_fst, QuadExt.ofR_fst, QuadExt.ofR_snd,
        QuadExt.s_fst, QuadExt.s_snd, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    · have hcard : S.card = 2 * (S.card / 2) := by omega
      rw [ite_eq_right hodd]
      conv_lhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
  unfold QPlus3 elemSym
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, Finset.mul_sum]
  have hrhs : ∑ r ∈ Finset.range 4, ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard (2 * r + 1),
        κ ^ r * ∏ w ∈ S, z w =
      ∑ r ∈ Finset.range 4, ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard (2 * r + 1),
        κ ^ (S.card / 2) * ∏ w ∈ S, z w := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    have hc : S.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hS).2
    rw [show S.card / 2 = r by omega]
  rw [hrhs, ← Finset.sum_biUnion]
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ ↦ S) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro S hS
      have hodd : S.card % 2 = 1 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ 8 := by
        calc S.card ≤ Fintype.card (Cube.Vertex 3) := Finset.card_le_univ S
          _ = 8 := by decide
      refine Finset.mem_biUnion.mpr ⟨S.card / 2, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩
    · intro S hS
      obtain ⟨r, _, hrS⟩ := Finset.mem_biUnion.mp hS
      have hcard : S.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hrS).2
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · intro S hS
      have hodd : S.card % 2 = 1 := (Finset.mem_filter.mp hS).2
      rfl
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega

/-- All-plus edge-pairing identity on `pairHPlus t κ ≠ 0`. -/
theorem eval_mobiusTransform_QPlus_eq_pairing {K : Type*} [Field K] (t κ : K)
    (f : Cube.Vertex 4 → K) (hh : eval f (pairHPlus t κ) ≠ 0) :
    eval f (mobiusTransform t (QPlus κ)) =
      eval f (pairHPlus t κ) *
        eval (fun w ↦ (pairPhiPlus t κ).eval (f (Fin.insertNth 0 false w))
          (f (Fin.insertNth 0 true w))) (QPlus3 κ) := by
  rw [eval_mobiusTransform_QPlus_eq_prod_snd]
  have hΔ : ∀ w : Cube.Vertex 3,
      pairDeltaPlus t κ (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)) ≠ 0 := by
    rw [eval_pairHPlus, Finset.prod_ne_zero_iff] at hh
    exact fun w ↦ hh w (Finset.mem_univ w)
  have hsplit : (∏ v : Cube.Vertex 4,
      ((1 : QuadExt K κ) + (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f v))) =
      ∏ w : Cube.Vertex 3,
        (((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 false w))) *
         ((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 true w)))) := by
    let e : Bool × Cube.Vertex 3 ≃ Cube.Vertex 4 :=
      { toFun := fun p ↦ Fin.insertNth 0 p.1 p.2
        invFun := fun v ↦ (v 0, Fin.removeNth 0 v)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by simp }
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ mul_comm _ _
  have hpair : ∀ w : Cube.Vertex 3,
      (((1 : QuadExt K κ) +
        (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 false w))) *
       ((1 : QuadExt K κ) +
        (QuadExt.ofR t + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 true w)))) =
      QuadExt.ofR (pairDeltaPlus t κ (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w))) *
        (1 + QuadExt.s (κ := κ) *
          QuadExt.ofR ((pairPhiPlus t κ).eval (f (Fin.insertNth 0 false w))
            (f (Fin.insertNth 0 true w)))) := by
    intro w
    set a := f (Fin.insertNth 0 false w)
    set b := f (Fin.insertNth 0 true w)
    have hΔw : pairDeltaPlus t κ a b ≠ 0 := hΔ w
    have hφ : (pairPhiPlus t κ).eval a b = (a + b + 2 * t * a * b) / pairDeltaPlus t κ a b := by
      simp [pairPhiPlus, pairDeltaPlus, RatFun2.eval]
    rw [hφ]
    apply QuadExt.ext
    · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
        QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
        QuadExt.s_snd, pairDeltaPlus]
      ring
    · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
        QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
        QuadExt.s_snd]
      field_simp
      ring
  rw [hsplit, Finset.prod_congr rfl fun w _ ↦ hpair w, Finset.prod_mul_distrib,
    ← map_prod, ← eval_pairHPlus]
  simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, zero_mul, add_zero,
    prod_one_add_s_snd_QPlus3]

/-! ## E1-edge failure of `mobiusTransform t (QPlus κ)` -/

private theorem eval_mobiusTransform_QPlus_zero {K : Type*} [CommRing K] (t κ : K) :
    eval 0 (mobiusTransform t (QPlus κ)) = 0 := by
  rw [eval_mobiusTransform_QPlus_eq_prod_snd]
  simp

private theorem eval_pderiv_mobiusTransform_QPlus_zero {K : Type*} [CommRing K] (t κ : K)
    (v : Cube.Vertex 4) :
    eval 0 (pderiv v (mobiusTransform t (QPlus κ))) = 1 := by
  classical
  rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
  have hpow : ({v} : Finset (Cube.Vertex 4)).powerset = {∅, {v}} := by
    ext S; simp [Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty v).symm, coeff_QPlus_sqExp, coeff_QPlus_sqExp]
  simp

private theorem localPoleFree_one_plus {K : Type*} [Field K] (b : Bool) (f : Cube.Vertex 4 → K) :
    LocalPoleFree (1 : MobPair K) b f := fun v ↦ by
  have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
    unfold component; split_ifs <;> rfl
  simp [NonPole, hc]

private theorem actSystem_one_plus {K : Type*} [Field K] (Q : (Cube.Vertex 4 → K) → K)
    (b : Bool) (f : Cube.Vertex 4 → K) :
    actSystem (1 : MobPair K) (autonomous Q) b f ↔ Q f = 0 := by
  have : (fun v ↦ mob (component (1 : MobPair K) (vertexParity b v))⁻¹ (f v)) = f := by
    funext v
    have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
      unfold component; split_ifs <;> rfl
    simp [hc, mob]
  simp only [actSystem, autonomous, this]

/-- Explicit potential lift of `mobiusTransform t (QPlus κ)` along direction 0 with `γ = 1`. -/
theorem potentialLift_mobius_QPlus {K : Type*} [Field K] [CharZero K] (t κ : K)
    (hirr : Irreducible (mobiusTransform t (QPlus κ))) :
    PotentialLift (polyFn (mobiusTransform t (QPlus κ))) 0 1 false
      (fun _ ↦ pairPhiPlus t κ) (fun z ↦ eval z (QPlus3 κ) = 0) (pairHPlus t κ) := by
  have hgen : GenericIn {f | eval f (pairHPlus t κ) ≠ 0}
      (SolLocus (polyFn (mobiusTransform t (QPlus κ))) 1 false) :=
    genericIn_of_irreducible_multiaffine hirr (degreeOf_mobiusTransform_le_one t (QPlus κ) top4V)
      0 (eval_mobiusTransform_QPlus_zero t κ)
      (by rw [eval_pderiv_mobiusTransform_QPlus_zero]; exact one_ne_zero)
      (by rw [eval_pairHPlus_zero]; exact one_ne_zero)
  refine ⟨hgen, fun f hf ↦ ⟨localPoleFree_one_plus false f, fun w ↦ ?_, ?_⟩⟩
  · have hΔ := eval_pairHPlus t κ f ▸ hf
    rw [Finset.prod_ne_zero_iff] at hΔ
    have hw := hΔ w (Finset.mem_univ w)
    simpa [RatFun2.Defined, pairPhiPlus, pairDeltaPlus] using hw
  · rw [actSystem_one_plus]
    change eval f (mobiusTransform t (QPlus κ)) = 0 ↔ _
    rw [eval_mobiusTransform_QPlus_eq_pairing t κ f hf, mul_eq_zero]
    simp [hf]

/-- Every irreducible Möbius transform of `QPlus κ` fails `E1Edge`. -/
theorem not_e1Edge_of_mobius_QPlus {K : Type*} [Field K] [CharZero K] (t κ : K)
    (hirr : Irreducible (mobiusTransform t (QPlus κ))) :
    ¬ E1Edge (polyFn (mobiusTransform t (QPlus κ))) :=
  fun h ↦ h _ _ _ _ _ _ (potentialLift_mobius_QPlus t κ hirr)

/-! ## Conditional BHCC exclusion at an all-plus constant root -/

private noncomputable def shiftEquivPlus {K : Type*} [Field K] (c : K) :
    MvPolynomial (Cube.Vertex 4) K ≃ₐ[K] MvPolynomial (Cube.Vertex 4) K :=
  AlgEquiv.ofAlgHom
    (aeval fun v ↦ X v + C c)
    (aeval fun v ↦ X v - C c)
    (by apply MvPolynomial.algHom_ext; intro v; simp)
    (by apply MvPolynomial.algHom_ext; intro v; simp)

private theorem shiftEquivPlus_eq_substitute {K : Type*} [Field K] (c : K)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    shiftEquivPlus c P = AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ c) P := by
  have h : (shiftEquivPlus c : MvPolynomial (Cube.Vertex 4) K →ₐ[K] MvPolynomial (Cube.Vertex 4) K) =
      bind₁ (fun v ↦ C 1 * X v + C c) := by
    apply MvPolynomial.algHom_ext; intro v; simp [shiftEquivPlus]
  exact AlgHom.congr_fun h P

private theorem eval_shiftEquivPlus {K : Type*} [Field K] (c : K) (f : Cube.Vertex 4 → K)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    eval f (shiftEquivPlus c P) = eval (fun v ↦ f v + c) P := by
  rw [shiftEquivPlus_eq_substitute, AffineCubeConjugacy.eval_substitute]; simp

private theorem pderiv_shiftEquivPlus {K : Type*} [Field K] (c : K) (v : Cube.Vertex 4)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    pderiv v (shiftEquivPlus c P) = shiftEquivPlus c (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftEquivPlus]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
    have hX : shiftEquivPlus c (X u) = X u + C c := by simp [shiftEquivPlus]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hX, ih]
    simp only [map_add, pderiv_C, add_zero, pderiv_X]
    by_cases huv : u = v
    · subst huv; simp
    · simp [Pi.single_eq_of_ne huv]

private theorem degreeOf_shiftEquivPlus_le_one {K : Type*} [Field K] (c : K)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (v : Cube.Vertex 4) :
    (shiftEquivPlus c P).degreeOf v ≤ 1 := by
  classical
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hP]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hterm : shiftEquivPlus c (C (P.coeff (sqExp S)) * ∏ u ∈ S, X u) =
      ∑ T ∈ S.powerset, C (P.coeff (sqExp S) * c ^ (S.card - T.card)) * ∏ u ∈ T, X u := by
    rw [map_mul, map_prod]
    have hC : shiftEquivPlus c (C (P.coeff (sqExp S))) = C (P.coeff (sqExp S)) := by simp [shiftEquivPlus]
    have hX : ∀ u ∈ S, shiftEquivPlus c (X u) = X u + C c := fun u _ ↦ by simp [shiftEquivPlus]
    rw [hC, Finset.prod_congr rfl hX, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT), ← map_pow,
      map_mul]
    ring
  rw [hterm]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one T v)

private def transGLPlus {K : Type*} [Field K] (c : K) : GL (Fin 2) K :=
  ⟨!![1, -c; 0, 1], !![1, c; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem nonPole_transGLPlus_inv {K : Type*} [Field K] (c y : K) :
    NonPole (transGLPlus c)⁻¹ y := by
  simp [NonPole, transGLPlus]

private theorem mob_transGLPlus_inv {K : Type*} [Field K] (c y : K) :
    mob (transGLPlus c)⁻¹ y = y + c := by
  simp [mob, transGLPlus]

/-- Conditional on the all-degree all-plus classification, no `IsBHCCPoly` polynomial over an
algebraically closed characteristic-zero field has a constant root with constant nonzero gradient. -/
theorem not_isBHCCPoly_of_allplus_constantRoot_of_classification.{u}
    (hclass : ∀ {K : Type u} [Field K] [CharZero K] (P : MvPolynomial (Cube.Vertex 4) K),
      (∀ v, P.degreeOf v ≤ 1) → Consistent5 (polyFn P) → eval 0 P = 0 →
      (∀ v, eval 0 (pderiv v P) = 1) → ∃ t κ : K, P = mobiusTransform t (QPlus κ))
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (P : MvPolynomial (Cube.Vertex 4) K) (c l : K) (hl : l ≠ 0)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l) : False := by
  set P₀ : MvPolynomial (Cube.Vertex 4) K := C l⁻¹ * shiftEquivPlus c P
  have hP₀_eval : ∀ f : Cube.Vertex 4 → K, polyFn P₀ f = l⁻¹ * polyFn P (fun v ↦ f v + c) := by
    intro f; simp [P₀, polyFn, eval_shiftEquivPlus]
  have hP₀_ma : ∀ v, P₀.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_shiftEquivPlus_le_one c hbhcc.multiaffine v)
  have hP₀_cons : Consistent5 (polyFn P₀) := by
    obtain ⟨_, _, _, hc, _, _⟩ := hbhcc
    refine AffineCubeConjugacy.consistent5_of_face_affine (fun _ ↦ 1) (fun _ ↦ c) (fun _ _ ↦ l)
      (fun _ ↦ one_ne_zero) (fun _ _ ↦ hl) (fun i b f ↦ ?_) hc
    rw [hP₀_eval]
    simp only [one_mul, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  have hP₀_zero : eval 0 P₀ = 0 := by
    have h := hP₀_eval 0
    simp only [polyFn, Pi.zero_apply, zero_add] at h
    have hroot' : eval (fun _ ↦ c) P = 0 := hroot
    rw [h, hroot', mul_zero]
  have hP₀_grad : ∀ v, eval 0 (pderiv v P₀) = 1 := by
    intro v
    simp only [P₀, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      pderiv_shiftEquivPlus, map_mul, eval_C, eval_shiftEquivPlus, Pi.zero_apply, zero_add, hgrad v]
    exact inv_mul_cancel₀ hl
  obtain ⟨t, κ, hP₀_eq⟩ := hclass P₀ hP₀_ma hP₀_cons hP₀_zero hP₀_grad
  have hP₀_irr : Irreducible P₀ := by
    have hP_irr : Irreducible P := irreducible_of_absIrreducible_of_isAlgClosed hbhcc.1
    have hshift_irr : Irreducible (shiftEquivPlus c P) := hP_irr.map (shiftEquivPlus c).toMulEquiv
    have hunit : IsUnit (C l⁻¹ : MvPolynomial (Cube.Vertex 4) K) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)).map C
    exact (Associated.irreducible ⟨hunit.unit, mul_comm _ _⟩ hshift_irr)
  have hmob_irr : Irreducible (mobiusTransform t (QPlus κ)) := hP₀_eq ▸ hP₀_irr
  have hlift := potentialLift_mobius_QPlus t κ hmob_irr
  rw [← hP₀_eq] at hlift
  let γ : MobPair K := (transGLPlus c, transGLPlus c)
  have hpf : ∀ f : Cube.Vertex 4 → K, LocalPoleFree γ false f := fun f v ↦ by
    have hc : component γ (vertexParity false v) = transGLPlus c := by
      unfold component; split_ifs <;> rfl
    rw [hc]; exact nonPole_transGLPlus_inv c (f v)
  have hact : ∀ f : Cube.Vertex 4 → K,
      actSystem γ (autonomous (polyFn P)) false f ↔ polyFn P₀ f = 0 := by
    intro f
    have hpull : (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) =
        fun v ↦ f v + c := by
      funext v
      have hc : component γ (vertexParity false v) = transGLPlus c := by
        unfold component; split_ifs <;> rfl
      rw [hc, mob_transGLPlus_inv]
    change polyFn P (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) = 0 ↔ _
    rw [hpull, hP₀_eval, mul_eq_zero, or_iff_right (inv_ne_zero hl)]
  have hsol : SolLocus (polyFn P) γ false = SolLocus (polyFn P₀) 1 false := by
    ext f; rw [solLocus_one]
    simp only [SolLocus, Set.mem_ofPred_eq, hpf, true_and, hact]
  have hliftP : PotentialLift (polyFn P) 0 γ false (fun _ ↦ pairPhiPlus t κ)
      (fun z ↦ eval z (QPlus3 κ) = 0) (pairHPlus t κ) := by
    refine ⟨hsol.symm ▸ hlift.1, fun f hf ↦ ?_⟩
    obtain ⟨_, hdef, hiff⟩ := hlift.2 f hf
    rw [actSystem_one_plus] at hiff
    exact ⟨hpf f, hdef, (hact f).trans hiff⟩
  exact hbhcc.e1Edge 0 γ false (fun _ ↦ pairPhiPlus t κ) (fun z ↦ eval z (QPlus3 κ) = 0)
    (pairHPlus t κ) hliftP

end IntegrableSystems.BHCC.AllDegConstBg
