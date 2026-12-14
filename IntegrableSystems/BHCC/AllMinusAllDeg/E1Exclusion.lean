module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.Spec
public import IntegrableSystems.BHCC.GenericUniqueSolvability
public import IntegrableSystems.BHCC.AffineCubeConjugacy
public import IntegrableSystems.BHCC.Top4
public import Mathlib.Algebra.CharZero.Infinite

/-!
# E1-edge exclusion for `mobiusTransform t (Qκ κ)` and BHCC consequence

Proves:
- the edge-pairing identity `eval f (mobiusTransform t (Qκ κ)) = -eval f (pairH t κ) * eval (...) (Qκ3 κ)`
  using `QuadExt K κ` uniformly (including `κ = 0`);
- `genericIn_of_irreducible_multiaffine`: exact Zariski genericity of `{h ≠ 0}` in the solution
  locus of an irreducible multiaffine polynomial `P`;
- `not_e1Edge_of_mobius_Qκ`: every irreducible `mobiusTransform t (Qκ κ)` fails `E1Edge`;
- `not_isBHCCPoly_of_allminus_constantRoot_of_classification`: conditional on the all-degree
  alternating-background classification, no `IsBHCCPoly` polynomial over an algebraically closed
  characteristic-zero field has a constant root with gradient a nonzero multiple of `g4`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial

/-! ## Edge-pairing identity via `QuadExt K κ` -/

/-- Edge pairing denominator `Δ(a, b) = 1 + t (a + b) + (t² - κ) a b`. -/
def pairDelta {K : Type*} [CommRing K] (t κ a b : K) : K :=
  1 + t * (a + b) + (t ^ 2 - κ) * a * b

/-- Edge potential `φ(a, b) = (b - a) / Δ(a, b)` along direction 0. -/
noncomputable def pairPhi {K : Type*} [Field K] (t κ : K) : RatFun2 K :=
  ⟨X 1 - X 0, 1 + C t * (X 0 + X 1) + C (t ^ 2 - κ) * X 0 * X 1⟩

/-- Product of the eight edge denominators `h(X) = ∏_{w ∈ {0,1}³} Δ(X_{0w}, X_{1w})`. -/
noncomputable def pairH {K : Type*} [CommRing K] (t κ : K) : MvPolynomial (Cube.Vertex 4) K :=
  ∏ w : Cube.Vertex 3,
    (1 + C t * (X (Fin.insertNth 0 false w) + X (Fin.insertNth 0 true w)) +
      C (t ^ 2 - κ) * X (Fin.insertNth 0 false w) * X (Fin.insertNth 0 true w))

theorem eval_pairH {K : Type*} [CommRing K] (t κ : K) (f : Cube.Vertex 4 → K) :
    eval f (pairH t κ) =
      ∏ w : Cube.Vertex 3, pairDelta t κ (f (Fin.insertNth 0 false w))
        (f (Fin.insertNth 0 true w)) := by
  simp [pairH, pairDelta, map_prod]

theorem eval_pairH_zero {K : Type*} [CommRing K] (t κ : K) :
    eval 0 (pairH t κ) = 1 := by
  rw [eval_pairH]
  simp [pairDelta]

private theorem coeff_Qκ_sqExp {R : Type*} [CommRing R] (κ : R) (S : Finset (Cube.Vertex 4)) :
    (Qκ κ).coeff (sqExp S) =
      if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ v ∈ S, g4 v else 0 := by
  classical
  simp only [Qκ, elemSymSigned, coeff_sum, coeff_C_mul]
  have hterm : ∀ r ∈ Finset.range 8,
      κ ^ r * ∑ T ∈ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard (2 * r + 1),
          (∏ v ∈ T, (C (altSign R v) * X v : MvPolynomial (Cube.Vertex 4) R)).coeff (sqExp S) =
      if S.card = 2 * r + 1 then κ ^ r * ∏ v ∈ S, g4 v else 0 := by
    intro r _
    have hinner : ∀ T ∈ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard (2 * r + 1),
        (∏ v ∈ T, (C (altSign R v) * X v : MvPolynomial (Cube.Vertex 4) R)).coeff (sqExp S) =
        if T = S then ∏ v ∈ S, g4 v else 0 := by
      intro T _
      have hprod : (∏ v ∈ T, (C (altSign R v) * X v : MvPolynomial (Cube.Vertex 4) R)) =
          C (∏ v ∈ T, altSign R v) * ∏ v ∈ T, X v := by
        rw [Finset.prod_mul_distrib, map_prod]
      rw [hprod, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      by_cases hTS : T = S
      · subst hTS; simp
      · have hne : sqExp T ≠ sqExp S := fun h ↦ hTS (sqExp_injective h)
        simp [hTS, hne]
    rw [Finset.sum_congr rfl hinner]
    by_cases hcard : S.card = 2 * r + 1
    · rw [ite_eq_left hcard, Finset.sum_eq_single S]
      · simp
      · intro T _ hTS; simp [hTS]
      · intro h
        exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩) h
    · rw [ite_eq_right hcard]
      have h0 : ∑ T ∈ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard (2 * r + 1),
          (if T = S then ∏ v ∈ S, g4 v else (0 : R)) = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        have hTS : T ≠ S := fun h ↦ hcard (h ▸ (Finset.mem_powersetCard.mp hT).2)
        simp [hTS]
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hle : S.card ≤ 16 := by
    calc S.card ≤ Fintype.card (Cube.Vertex 4) := Finset.card_le_univ S
      _ = 16 := by decide
  by_cases hodd : S.card % 2 = 1
  · rw [ite_eq_left hodd]
    have hr : S.card / 2 ∈ Finset.range 8 := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (S.card / 2)]
    · have : S.card = 2 * (S.card / 2) + 1 := by omega
      rw [ite_eq_left this]
    · intro r _ hne
      have : S.card ≠ 2 * r + 1 := by omega
      rw [ite_eq_right this]
    · intro h; exact absurd hr h
  · rw [ite_eq_right hodd]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have : S.card ≠ 2 * r + 1 := by omega
    rw [ite_eq_right this]

private theorem eval_mobiusTransform_Qκ_eq_prod_snd {R : Type*} [CommRing R] (t κ : R)
    (f : Cube.Vertex 4 → R) :
    eval f (mobiusTransform t (Qκ κ)) =
      (∏ v : Cube.Vertex 4,
        (1 + (QuadExt.ofR (κ := κ) t + QuadExt.s * QuadExt.ofR (g4 v)) * QuadExt.ofR (f v))).snd := by
  classical
  have hprod :
      (∏ v : Cube.Vertex 4,
        ((1 : QuadExt R κ) + (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 v)) * QuadExt.ofR (f v))) =
      ∑ S : Finset (Cube.Vertex 4),
        (QuadExt.s (κ := κ)) ^ S.card *
          QuadExt.ofR ((∏ v ∈ S, g4 v) * (∏ v ∈ S, f v) * ∏ v ∈ Sᶜ, (1 + t * f v)) := by
    have hsplit : ∀ v : Cube.Vertex 4,
        ((1 : QuadExt R κ) + (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 v)) * QuadExt.ofR (f v)) =
          QuadExt.s * QuadExt.ofR (g4 v * f v) + QuadExt.ofR (1 + t * f v) := by
      intro v; apply QuadExt.ext <;> simp
    rw [Finset.prod_congr rfl fun v _ ↦ hsplit v, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcompl : Finset.univ \ S = Sᶜ := by ext v; simp
    rw [hcompl, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
      mul_assoc, ← map_mul, Finset.prod_mul_distrib]
  rw [hprod, QuadExt.sum_snd]
  conv_lhs =>
    simp only [mobiusTransform, map_sum, map_mul, eval_C, map_prod, eval_X, map_add, map_one]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeff_Qκ_sqExp]
  by_cases hodd : S.card % 2 = 1
  · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
    rw [ite_eq_left hodd]
    conv_rhs => rw [hcard, QuadExt.s_pow_odd]
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add]
    ring
  · have hcard : S.card = 2 * (S.card / 2) := by omega
    rw [ite_eq_right hodd, zero_mul, zero_mul]
    conv_rhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]

private theorem weight_eq_sum' {n : ℕ} (v : Cube.Vertex n) :
    weight v = ∑ j : Fin n, if v j = true then 1 else 0 := by
  unfold weight
  rw [Finset.card_filter]

private theorem g4_insertNth_zero_false {R : Type*} [Ring R] (w : Cube.Vertex 3) :
    g4 (R := R) (Fin.insertNth 0 false w) = g3 w := by
  have hw : weight (Fin.insertNth 0 false w) = weight w := by
    rw [weight_eq_sum', weight_eq_sum', Fin.sum_univ_succ]
    simp [Fin.insertNth_apply_same]
  unfold g4 g3 altSign
  rw [hw]

private theorem g4_insertNth_zero_true {R : Type*} [Ring R] (w : Cube.Vertex 3) :
    g4 (R := R) (Fin.insertNth 0 true w) = -(g3 w) := by
  have hw : weight (Fin.insertNth 0 true w) = weight w + 1 := by
    rw [weight_eq_sum', weight_eq_sum', Fin.sum_univ_succ]
    simp [Fin.insertNth_apply_same, add_comm]
  unfold g4 g3 altSign
  rw [hw, pow_succ]
  simp

private def quadConj {R : Type*} [CommRing R] {κ : R} : QuadExt R κ →+* QuadExt R κ where
  toFun x := ⟨x.fst, -x.snd⟩
  map_one' := by apply QuadExt.ext <;> simp
  map_mul' a b := by apply QuadExt.ext; · simp
                     · simp; ring
  map_zero' := by apply QuadExt.ext <;> simp
  map_add' a b := by apply QuadExt.ext; · simp
                     · simp; ring

@[simp] private theorem quadConj_fst {R : Type*} [CommRing R] {κ : R} (x : QuadExt R κ) :
    (quadConj x).fst = x.fst := rfl
@[simp] private theorem quadConj_snd {R : Type*} [CommRing R] {κ : R} (x : QuadExt R κ) :
    (quadConj x).snd = -x.snd := rfl

/-- Edge-pairing identity on `pairH t κ ≠ 0`. -/
theorem eval_mobiusTransform_Qκ_eq_pairing {K : Type*} [Field K] (t κ : K)
    (f : Cube.Vertex 4 → K) (hh : eval f (pairH t κ) ≠ 0) :
    eval f (mobiusTransform t (Qκ κ)) =
      -eval f (pairH t κ) *
        eval (fun w ↦ (pairPhi t κ).eval (f (Fin.insertNth 0 false w))
          (f (Fin.insertNth 0 true w))) (Qκ3 κ) := by
  rw [eval_mobiusTransform_Qκ_eq_prod_snd]
  have hΔ : ∀ w : Cube.Vertex 3,
      pairDelta t κ (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)) ≠ 0 := by
    rw [eval_pairH, Finset.prod_ne_zero_iff] at hh
    exact fun w ↦ hh w (Finset.mem_univ w)
  have hsplit : (∏ v : Cube.Vertex 4,
      ((1 : QuadExt K κ) + (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 v)) * QuadExt.ofR (f v))) =
      ∏ w : Cube.Vertex 3,
        (((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 (Fin.insertNth 0 false w))) *
            QuadExt.ofR (f (Fin.insertNth 0 false w))) *
         ((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 (Fin.insertNth 0 true w))) *
            QuadExt.ofR (f (Fin.insertNth 0 true w)))) := by
    let e : Bool × Cube.Vertex 3 ≃ Cube.Vertex 4 :=
      { toFun := fun p ↦ Fin.insertNth 0 p.1 p.2
        invFun := fun v ↦ (v 0, Fin.removeNth 0 v)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by simp }
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ mul_comm _ _
  have hpair : ∀ w : Cube.Vertex 3,
      (((1 : QuadExt K κ) +
        (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 (Fin.insertNth 0 false w))) *
          QuadExt.ofR (f (Fin.insertNth 0 false w))) *
       ((1 : QuadExt K κ) +
        (QuadExt.ofR t + QuadExt.s * QuadExt.ofR (g4 (Fin.insertNth 0 true w))) *
          QuadExt.ofR (f (Fin.insertNth 0 true w)))) =
      QuadExt.ofR (pairDelta t κ (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w))) *
        quadConj (1 + QuadExt.s (κ := κ) *
          QuadExt.ofR (g3 w * (pairPhi t κ).eval (f (Fin.insertNth 0 false w))
            (f (Fin.insertNth 0 true w)))) := by
    intro w
    set a := f (Fin.insertNth 0 false w)
    set b := f (Fin.insertNth 0 true w)
    have hε : g3 (R := K) w * g3 w = 1 := altSign_sq w
    have hΔw : pairDelta t κ a b ≠ 0 := hΔ w
    have hφ : (pairPhi t κ).eval a b = (b - a) / pairDelta t κ a b := by
      simp [pairPhi, pairDelta, RatFun2.eval]
    rw [g4_insertNth_zero_false, g4_insertNth_zero_true, hφ]
    apply QuadExt.ext
    · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
        QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
        QuadExt.s_snd, quadConj_fst, quadConj_snd, pairDelta]
      linear_combination -κ * a * b * hε
    · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
        QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
        QuadExt.s_snd, quadConj_fst, quadConj_snd]
      field_simp
      ring
  rw [hsplit, Finset.prod_congr rfl fun w _ ↦ hpair w, Finset.prod_mul_distrib,
    ← map_prod, ← map_prod, ← eval_pairH]
  simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, quadConj_snd, zero_mul,
    add_zero, QuadExt.prod_one_add_s_snd_3]
  ring

/-! ## Exact Zariski genericity for irreducible multiaffine polynomials -/

private theorem exists_eval_ne_zero' {K : Type*} [Field K] [Infinite K] {σ : Type*}
    {p : MvPolynomial σ K} (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

/-- Exact `GenericIn` criterion for an irreducible multiaffine polynomial `P` and a principal open
`{h ≠ 0}` containing a regular point `x₀` of `P = 0`. -/
theorem genericIn_of_irreducible_multiaffine {K : Type*} [Field K] [Infinite K]
    {P h : MvPolynomial (Cube.Vertex 4) K}
    (hirr : Irreducible P) (hma : P.degreeOf top4V ≤ 1)
    (x₀ : Cube.Vertex 4 → K) (hP0 : eval x₀ P = 0)
    (hA0 : eval x₀ (pderiv top4V P) ≠ 0) (hh0 : eval x₀ h ≠ 0) :
    GenericIn {f | eval f h ≠ 0} (SolLocus (polyFn P) 1 false) := by
  classical
  rw [solLocus_one]
  refine ⟨⟨x₀, hP0, hh0⟩, fun g ⟨f₀, hf₀P, hf₀g⟩ ↦ ?_⟩
  let σ := {w : Cube.Vertex 4 // w ≠ top4V}
  let e : Option σ ≃ Cube.Vertex 4 := Equiv.optionSubtypeNe top4V
  let Φ : MvPolynomial (Cube.Vertex 4) K ≃ₐ[K] Polynomial (MvPolynomial σ K) :=
    (renameEquiv K e.symm).trans (optionEquivLeft K σ)
  have he_top : e.symm top4V = none := e.symm_apply_eq.mpr rfl
  have hΦ_eval : ∀ (q : MvPolynomial (Cube.Vertex 4) K) (s : σ → K) (y : K),
      ((Φ q).map (eval s)).eval y =
        eval (fun v : Cube.Vertex 4 ↦ (e.symm v).elim y s) q := by
    intro q s y
    dsimp [Φ]
    rw [← optionEquivLeft_elim_eval, renameEquiv_apply, eval_rename]
    rfl
  have hΦ_deg : (Φ P).natDegree ≤ 1 := by
    dsimp [Φ]
    rw [natDegree_optionEquivLeft, renameEquiv_apply]
    have hdeg : (rename e.symm P).degreeOf none = P.degreeOf top4V := by
      have h := degreeOf_rename_of_injective (p := P) e.symm.injective top4V
      rwa [he_top] at h
    rwa [hdeg]
  set B : MvPolynomial σ K := (Φ P).coeff 0
  set A : MvPolynomial σ K := (Φ P).coeff 1
  have hΦP : Φ P = Polynomial.C B + Polynomial.C A * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp [B]
    · simp [A]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add]
      have hgt : (Φ P).natDegree < k + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp
  have hA_eval : ∀ (s : σ → K) (y : K),
      eval s A = eval (fun v ↦ (e.symm v).elim y s) (pderiv top4V P) := by
    intro s y
    have hdp : Φ (pderiv top4V P) = (Φ P).derivative := by
      dsimp [Φ]
      rw [renameEquiv_apply, renameEquiv_apply, ← GenericUniqueSolvability.optionEquivLeft_pderiv]
      congr 1
      have h1 := pderiv_rename e.symm.injective top4V P
      rw [he_top] at h1
      exact h1.symm
    have hder : (Φ P).derivative = Polynomial.C A := by
      rw [hΦP]; simp
    have h := hΦ_eval (pderiv top4V P) s y
    rw [hdp, hder, Polynomial.map_C, Polynomial.eval_C] at h
    exact h
  set s₀ : σ → K := fun w ↦ x₀ w.val
  have hx₀_eq : (fun v : Cube.Vertex 4 ↦ (e.symm v).elim (x₀ top4V) s₀) = x₀ := by
    funext v
    have happ := e.apply_symm_apply v
    cases hv : e.symm v with
    | none =>
      rw [hv] at happ
      change top4V = v at happ
      subst happ
      rfl
    | some w =>
      rw [hv] at happ
      change w.val = v at happ
      subst happ
      rfl
  have hAs₀ : eval s₀ A ≠ 0 := by
    rw [hA_eval s₀ (x₀ top4V), hx₀_eq]
    exact hA0
  have hA_ne : A ≠ 0 := fun h ↦ hAs₀ (by simp [h])
  have hΦP_deg1 : (Φ P).natDegree = 1 :=
    le_antisymm hΦ_deg (Polynomial.le_natDegree_of_ne_zero hA_ne)
  -- Cleared numerator `numQ q = ∑_{i=0}^{deg} (Φ q).coeff i * (-B)^i * A^(deg - i)`
  let numQ (q : MvPolynomial (Cube.Vertex 4) K) : MvPolynomial σ K :=
    ∑ i ∈ Finset.range ((Φ q).natDegree + 1),
      (Φ q).coeff i * (-B) ^ i * A ^ ((Φ q).natDegree - i)
  have hnum_eval : ∀ (q : MvPolynomial (Cube.Vertex 4) K) (s : σ → K), eval s A ≠ 0 →
      eval s (numQ q) =
        (eval s A) ^ (Φ q).natDegree *
          eval (fun v ↦ (e.symm v).elim (-(eval s B) / eval s A) s) q := by
    intro q s hsA
    rw [← hΦ_eval q s (-(eval s B) / eval s A),
      Polynomial.eval_eq_sum_range' (n := (Φ q).natDegree + 1)
        (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp only [numQ, map_sum, map_mul, map_pow, map_neg, Polynomial.coeff_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ (Φ q).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_pow]
    have hpow : (eval s A) ^ (Φ q).natDegree = (eval s A) ^ i * (eval s A) ^ ((Φ q).natDegree - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    rw [hpow]
    have hAi : (eval s A) ^ i ≠ 0 := pow_ne_zero i hsA
    field_simp
  have hP_zero_at : ∀ (s : σ → K), eval s A ≠ 0 →
      eval (fun v ↦ (e.symm v).elim (-(eval s B) / eval s A) s) P = 0 := by
    intro s hsA
    rw [← hΦ_eval P s (-(eval s B) / eval s A), hΦP]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
    ring
  have hnum_h_ne : numQ h ≠ 0 := by
    intro h0
    have hP_s₀ : eval s₀ B + eval s₀ A * x₀ top4V = 0 := by
      have := hΦ_eval P s₀ (x₀ top4V)
      rw [hx₀_eq, hP0, hΦP] at this
      simpa using this
    have hxtop : x₀ top4V = -(eval s₀ B) / eval s₀ A := by
      field_simp [hAs₀]
      linear_combination hP_s₀
    have hev := hnum_eval h s₀ hAs₀
    rw [h0, map_zero, ← hxtop, hx₀_eq] at hev
    exact mul_ne_zero (pow_ne_zero _ hAs₀) hh0 hev.symm
  have hnum_g_ne : numQ g ≠ 0 := by
    intro h0
    set N := (Φ g).natDegree
    have hdvd_prod : Φ P ∣ Polynomial.C (A ^ N) * Φ g := by
      have hdecomp : Polynomial.C (A ^ N) * Φ g - Polynomial.C (numQ g) =
          ∑ i ∈ Finset.range (N + 1),
            Polynomial.C ((Φ g).coeff i * A ^ (N - i)) *
              ((Polynomial.C A * Polynomial.X) ^ i - (Polynomial.C (-B)) ^ i) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (Φ g) (Nat.lt_succ_self N)]
        simp only [numQ, map_sum, Finset.mul_sum]
        change (∑ i ∈ Finset.range (N + 1),
              Polynomial.C (A ^ N) * (Polynomial.C ((Φ g).coeff i) * Polynomial.X ^ i)) -
            (∑ i ∈ Finset.range (N + 1),
              Polynomial.C ((Φ g).coeff i * (-B) ^ i * A ^ (N - i))) = _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, mul_sub]
        have hAN : Polynomial.C (A ^ N) =
            Polynomial.C (A ^ (N - i)) * Polynomial.C (A ^ i) := by
          rw [← map_mul, ← pow_add, Nat.sub_add_cancel hi_le]
        rw [hAN]
        simp only [map_mul]
        ring
      rw [h0, map_zero, sub_zero] at hdecomp
      rw [hdecomp]
      refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
      have hlin : Φ P = Polynomial.C A * Polynomial.X - Polynomial.C (-B) := by
        rw [hΦP, map_neg]; ring
      rw [hlin]
      exact sub_dvd_pow_sub_pow _ _ i
    have hΦP_irr : Irreducible (Φ P) := hirr.map Φ.toMulEquiv
    have hΦP_prime : Prime (Φ P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hΦP_irr
    rcases hΦP_prime.dvd_or_dvd hdvd_prod with hdvdC | hdvdg
    · obtain ⟨H, hH⟩ := hdvdC
      have hAN_ne : (Polynomial.C (A ^ N) : Polynomial (MvPolynomial σ K)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero N hA_ne)
      have hH_ne : H ≠ 0 := right_ne_zero_of_mul (hH ▸ hAN_ne)
      have hdeg := congrArg Polynomial.natDegree hH
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hΦP_irr.ne_zero hH_ne, hΦP_deg1] at hdeg
      omega
    · obtain ⟨H, hH⟩ := hdvdg
      have hPg : P ∣ g := ⟨Φ.symm H, by
        have := congrArg Φ.symm hH
        simpa using this⟩
      obtain ⟨Q, hQ⟩ := hPg
      have hf₀P' : eval f₀ P = 0 := hf₀P
      have : eval f₀ g = 0 := by rw [hQ, map_mul, hf₀P', zero_mul]
      exact hf₀g this
  have hprod_ne : A * numQ h * numQ g ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA_ne hnum_h_ne) hnum_g_ne
  obtain ⟨s, hs⟩ := exists_eval_ne_zero' hprod_ne
  simp only [map_mul, mul_ne_zero_iff] at hs
  set f : Cube.Vertex 4 → K := fun v ↦ (e.symm v).elim (-(eval s B) / eval s A) s
  refine ⟨f, ⟨hP_zero_at s hs.1.1, ?_⟩, ?_⟩
  · intro hh_zero
    have hev := hnum_eval h s hs.1.1
    rw [hh_zero, mul_zero] at hev
    exact hs.1.2 hev
  · intro hg_zero
    have hev := hnum_eval g s hs.1.1
    rw [hg_zero, mul_zero] at hev
    exact hs.2 hev

/-! ## E1-edge failure of `mobiusTransform t (Qκ κ)` -/

private theorem eval_mobiusTransform_Qκ_zero {K : Type*} [CommRing K] (t κ : K) :
    eval 0 (mobiusTransform t (Qκ κ)) = 0 := by
  rw [eval_mobiusTransform_Qκ_eq_prod_snd]
  simp

private theorem eval_pderiv_mobiusTransform_Qκ_zero {K : Type*} [CommRing K] (t κ : K)
    (v : Cube.Vertex 4) :
    eval 0 (pderiv v (mobiusTransform t (Qκ κ))) = g4 v := by
  classical
  have hP := degreeOf_mobiusTransform_le_one t (Qκ κ)
  rw [eq_sum_sqExp_of_multiaffine hP, map_sum, map_sum]
  have hterm : ∀ S : Finset (Cube.Vertex 4),
      eval 0 (pderiv v (C ((mobiusTransform t (Qκ κ)).coeff (sqExp S)) * ∏ u ∈ S, X u)) =
        if S = {v} then (mobiusTransform t (Qκ κ)).coeff (sqExp {v}) else 0 := by
    intro S
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C]
    have hpd : pderiv v (∏ u ∈ S, (X u : MvPolynomial (Cube.Vertex 4) K)) =
        if v ∈ S then ∏ u ∈ S.erase v, X u else 0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Derivation.leibniz, ih]
        by_cases hva : v = a
        · subst hva
          simp only [Finset.mem_insert_self, ite_true, Finset.erase_insert ha, pderiv_X_self,
            ite_eq_right ha, smul_eq_mul, mul_zero, zero_add, mul_one]
        · have hne : a ≠ v := Ne.symm hva
          simp only [Finset.mem_insert, hva, false_or, pderiv_X_of_ne hne, smul_eq_mul,
            mul_zero, add_zero]
          by_cases hvS : v ∈ S
          · rw [ite_eq_left hvS, ite_eq_left hvS, Finset.erase_insert_of_ne hne,
              Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
          · simp [hvS]
    rw [hpd]
    by_cases hvS : v ∈ S
    · rw [ite_eq_left hvS, map_prod]
      by_cases hS : S = {v}
      · subst hS; simp
      · rw [ite_eq_right hS]
        have hne : (S.erase v).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          apply hS
          ext u
          simp only [Finset.mem_singleton]
          constructor
          · intro hu
            by_contra huv
            have : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
            rw [hempty] at this
            exact Finset.notMem_empty u this
          · rintro rfl; exact hvS
        obtain ⟨u, hu⟩ := hne
        rw [Finset.prod_eq_zero hu (by simp), mul_zero]
    · have hS : S ≠ {v} := fun h ↦ hvS (h ▸ Finset.mem_singleton_self v)
      simp [hvS, hS]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    coeff_mobiusTransform_sqExp]
  have hpow : ({v} : Finset (Cube.Vertex 4)).powerset = {∅, {v}} := by
    ext S; simp [Finset.subset_singleton_iff]
  have hne : (∅ : Finset (Cube.Vertex 4)) ≠ {v} := (Finset.singleton_ne_empty v).symm
  rw [hpow, Finset.sum_pair hne, coeff_Qκ_sqExp, coeff_Qκ_sqExp]
  simp

private theorem localPoleFree_one' {K : Type*} [Field K] (b : Bool) (f : Cube.Vertex 4 → K) :
    LocalPoleFree (1 : MobPair K) b f := fun v ↦ by
  have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
    unfold component; split_ifs <;> rfl
  simp [NonPole, hc]

private theorem actSystem_one' {K : Type*} [Field K] (Q : (Cube.Vertex 4 → K) → K)
    (b : Bool) (f : Cube.Vertex 4 → K) :
    actSystem (1 : MobPair K) (autonomous Q) b f ↔ Q f = 0 := by
  have : (fun v ↦ mob (component (1 : MobPair K) (vertexParity b v))⁻¹ (f v)) = f := by
    funext v
    have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
      unfold component; split_ifs <;> rfl
    simp [hc, mob]
  simp only [actSystem, autonomous, this]

/-- Explicit potential lift of `mobiusTransform t (Qκ κ)` along direction 0 with `γ = 1`. -/
theorem potentialLift_mobius_Qκ {K : Type*} [Field K] [CharZero K] (t κ : K)
    (hirr : Irreducible (mobiusTransform t (Qκ κ))) :
    PotentialLift (polyFn (mobiusTransform t (Qκ κ))) 0 1 false
      (fun _ ↦ pairPhi t κ) (fun z ↦ eval z (Qκ3 κ) = 0) (pairH t κ) := by
  have hgen : GenericIn {f | eval f (pairH t κ) ≠ 0}
      (SolLocus (polyFn (mobiusTransform t (Qκ κ))) 1 false) :=
    genericIn_of_irreducible_multiaffine hirr (degreeOf_mobiusTransform_le_one t (Qκ κ) top4V)
      0 (eval_mobiusTransform_Qκ_zero t κ)
      (by rw [eval_pderiv_mobiusTransform_Qκ_zero, g4_top]; exact one_ne_zero)
      (by rw [eval_pairH_zero]; exact one_ne_zero)
  refine ⟨hgen, fun f hf ↦ ⟨localPoleFree_one' false f, fun w ↦ ?_, ?_⟩⟩
  · have hΔ := eval_pairH t κ f ▸ hf
    rw [Finset.prod_ne_zero_iff] at hΔ
    have hw := hΔ w (Finset.mem_univ w)
    simpa [RatFun2.Defined, pairPhi, pairDelta] using hw
  · rw [actSystem_one']
    change eval f (mobiusTransform t (Qκ κ)) = 0 ↔ _
    rw [eval_mobiusTransform_Qκ_eq_pairing t κ f hf, mul_eq_zero, neg_eq_zero]
    simp [hf]

/-- Every irreducible Möbius transform of `Qκ κ` fails `E1Edge`. -/
theorem not_e1Edge_of_mobius_Qκ {K : Type*} [Field K] [CharZero K] (t κ : K)
    (hirr : Irreducible (mobiusTransform t (Qκ κ))) :
    ¬ E1Edge (polyFn (mobiusTransform t (Qκ κ))) :=
  fun h ↦ h _ _ _ _ _ _ (potentialLift_mobius_Qκ t κ hirr)

/-! ## Conditional BHCC exclusion at an alternating constant root -/

private noncomputable def shiftEquiv {K : Type*} [Field K] (c : K) :
    MvPolynomial (Cube.Vertex 4) K ≃ₐ[K] MvPolynomial (Cube.Vertex 4) K :=
  AlgEquiv.ofAlgHom
    (aeval fun v ↦ X v + C c)
    (aeval fun v ↦ X v - C c)
    (by apply MvPolynomial.algHom_ext; intro v; simp)
    (by apply MvPolynomial.algHom_ext; intro v; simp)

private theorem shiftEquiv_eq_substitute {K : Type*} [Field K] (c : K)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    shiftEquiv c P = AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ c) P := by
  have h : (shiftEquiv c : MvPolynomial (Cube.Vertex 4) K →ₐ[K] MvPolynomial (Cube.Vertex 4) K) =
      bind₁ (fun v ↦ C 1 * X v + C c) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [shiftEquiv]
  exact AlgHom.congr_fun h P

private theorem eval_shiftEquiv {K : Type*} [Field K] (c : K) (f : Cube.Vertex 4 → K)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    eval f (shiftEquiv c P) = eval (fun v ↦ f v + c) P := by
  rw [shiftEquiv_eq_substitute, AffineCubeConjugacy.eval_substitute]
  simp

private theorem pderiv_shiftEquiv {K : Type*} [Field K] (c : K) (v : Cube.Vertex 4)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    pderiv v (shiftEquiv c P) = shiftEquiv c (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftEquiv]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
    have hX : shiftEquiv c (X u) = X u + C c := by simp [shiftEquiv]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hX, ih]
    simp only [map_add, pderiv_C, add_zero, pderiv_X]
    by_cases huv : u = v
    · subst huv; simp
    · simp [Pi.single_eq_of_ne huv]

private theorem degreeOf_shiftEquiv_le_one {K : Type*} [Field K] (c : K)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (v : Cube.Vertex 4) :
    (shiftEquiv c P).degreeOf v ≤ 1 := by
  classical
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hP]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hterm : shiftEquiv c (C (P.coeff (sqExp S)) * ∏ u ∈ S, X u) =
      ∑ T ∈ S.powerset, C (P.coeff (sqExp S) * c ^ (S.card - T.card)) * ∏ u ∈ T, X u := by
    rw [map_mul, map_prod]
    have hC : shiftEquiv c (C (P.coeff (sqExp S))) = C (P.coeff (sqExp S)) := by simp [shiftEquiv]
    have hX : ∀ u ∈ S, shiftEquiv c (X u) = X u + C c := fun u _ ↦ by simp [shiftEquiv]
    rw [hC, Finset.prod_congr rfl hX, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT), ← map_pow,
      map_mul]
    ring
  rw [hterm]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one T v)

private def transGL {K : Type*} [Field K] (c : K) : GL (Fin 2) K :=
  ⟨!![1, -c; 0, 1], !![1, c; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem nonPole_transGL_inv {K : Type*} [Field K] (c y : K) :
    NonPole (transGL c)⁻¹ y := by
  simp [NonPole, transGL]

private theorem mob_transGL_inv {K : Type*} [Field K] (c y : K) :
    mob (transGL c)⁻¹ y = y + c := by
  simp [mob, transGL]

/-- Conditional on the all-degree alternating-background classification, no `IsBHCCPoly` polynomial
over an algebraically closed characteristic-zero field has a constant root with gradient a nonzero
scalar multiple of `g4`. -/
theorem not_isBHCCPoly_of_allminus_constantRoot_of_classification.{u}
    (hclass : ∀ {K : Type u} [Field K] [CharZero K] (P : MvPolynomial (Cube.Vertex 4) K),
      (∀ v, P.degreeOf v ≤ 1) → Consistent5 (polyFn P) → eval 0 P = 0 →
      (∀ v, eval 0 (pderiv v P) = g4 v) → ∃ t κ : K, P = mobiusTransform t (Qκ κ))
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (P : MvPolynomial (Cube.Vertex 4) K) (c l : K) (hl : l ≠ 0)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l * g4 v) : False := by
  set P₀ : MvPolynomial (Cube.Vertex 4) K := C l⁻¹ * shiftEquiv c P
  have hP₀_eval : ∀ f : Cube.Vertex 4 → K, polyFn P₀ f = l⁻¹ * polyFn P (fun v ↦ f v + c) := by
    intro f
    simp [P₀, polyFn, eval_shiftEquiv]
  have hP₀_ma : ∀ v, P₀.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_shiftEquiv_le_one c hbhcc.multiaffine v)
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
  have hP₀_grad : ∀ v, eval 0 (pderiv v P₀) = g4 v := by
    intro v
    simp only [P₀, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      pderiv_shiftEquiv, map_mul, eval_C, eval_shiftEquiv, Pi.zero_apply, zero_add, hgrad v]
    rw [← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  obtain ⟨t, κ, hP₀_eq⟩ := hclass P₀ hP₀_ma hP₀_cons hP₀_zero hP₀_grad
  have hP₀_irr : Irreducible P₀ := by
    have hP_irr : Irreducible P := irreducible_of_absIrreducible_of_isAlgClosed hbhcc.1
    have hshift_irr : Irreducible (shiftEquiv c P) := hP_irr.map (shiftEquiv c).toMulEquiv
    have hunit : IsUnit (C l⁻¹ : MvPolynomial (Cube.Vertex 4) K) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)).map C
    exact (Associated.irreducible ⟨hunit.unit, mul_comm _ _⟩ hshift_irr)
  have hmob_irr : Irreducible (mobiusTransform t (Qκ κ)) := hP₀_eq ▸ hP₀_irr
  have hlift := potentialLift_mobius_Qκ t κ hmob_irr
  rw [← hP₀_eq] at hlift
  let γ : MobPair K := (transGL c, transGL c)
  have hpf : ∀ f : Cube.Vertex 4 → K, LocalPoleFree γ false f := fun f v ↦ by
    have hc : component γ (vertexParity false v) = transGL c := by
      unfold component; split_ifs <;> rfl
    rw [hc]
    exact nonPole_transGL_inv c (f v)
  have hact : ∀ f : Cube.Vertex 4 → K,
      actSystem γ (autonomous (polyFn P)) false f ↔ polyFn P₀ f = 0 := by
    intro f
    have hpull : (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) =
        fun v ↦ f v + c := by
      funext v
      have hc : component γ (vertexParity false v) = transGL c := by
        unfold component; split_ifs <;> rfl
      rw [hc, mob_transGL_inv]
    change polyFn P (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) = 0 ↔ _
    rw [hpull, hP₀_eval, mul_eq_zero, or_iff_right (inv_ne_zero hl)]
  have hsol : SolLocus (polyFn P) γ false = SolLocus (polyFn P₀) 1 false := by
    ext f
    rw [solLocus_one]
    simp only [SolLocus, Set.mem_ofPred_eq, hpf, true_and, hact]
  have hliftP : PotentialLift (polyFn P) 0 γ false (fun _ ↦ pairPhi t κ)
      (fun z ↦ eval z (Qκ3 κ) = 0) (pairH t κ) := by
    refine ⟨hsol.symm ▸ hlift.1, fun f hf ↦ ?_⟩
    obtain ⟨_, hdef, hiff⟩ := hlift.2 f hf
    rw [actSystem_one'] at hiff
    exact ⟨hpf f, hdef, (hact f).trans hiff⟩
  exact hbhcc.e1Edge 0 γ false (fun _ ↦ pairPhi t κ) (fun z ↦ eval z (Qκ3 κ) = 0) (pairH t κ) hliftP

end IntegrableSystems.BHCC.AllMinusAllDeg
