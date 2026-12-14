module

public import IntegrableSystems.BHCC.GlobalO1.AllDegDiagRoot

/-!
# All-degree homogeneous scaling limits & projective 3-torus normalization

This module establishes two unconditional arbitrary-degree (`d ≤ 16`) global structural
theorems for `Consistent5` multiaffine polynomials:

1. **Projective 3-torus reduction of 4D `Thm12Norm` (`exists_projSegrePair_of_allDegDisc_ne_zero`):**
   Rescaling the 6-level affine frame `lam k` by `c ^ k` (`c = r 3 ≠ 0`) normalizes the
   fourth Segre coordinate to `r' 3 = 1`, collapsing the 4-torus `(Kˣ)⁴` to the projective
   3-torus `(p, q, s, 1) ∈ (Kˣ)³` (and collapsing all 16 sign corners to 8 projective corners,
   with `all_plus` and `all_minus` both mapping to `(1, 1, 1, 1)`!).
2. **All-degree highest and lowest homogeneous part `crossPoly4 = 0` theorems:**
   For EVERY multiaffine polynomial `P` of arbitrary degree `d ≤ 16` over an infinite field `K`
   with `GenericAgree4 (polyFn P)` (in particular EVERY `AllDegCandidate P` and `IsBHCCPoly P`):
   - `crossPoly4_topHomog_eq_zero`: its highest homogeneous part `homogSqPart P.totalDegree P`
     satisfies `∀ i : Fin 5, crossPoly4 (polyFn (homogSqPart P.totalDegree P)) i 0 = 0`;
   - `crossPoly4_lowHomog_eq_zero`: if `∀ k < m, homogSqPart k P = 0` (e.g. `m = 2` for any
     zero-gradient constant root `P(0) = 0, ∇P(0) = 0`), then its lowest homogeneous part
     `homogSqPart m P` satisfies `∀ i : Fin 5, crossPoly4 (polyFn (homogSqPart m P)) i 0 = 0`;
   - `consistent5_topHomog_of_regPoly4_ne_zero`, `consistent5_lowHomog_of_regPoly4_ne_zero`:
     whenever `regPoly4 ≠ 0` for the leading homogeneous part, that homogeneous part itself
     satisfies original `Consistent5`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg

section ProjectiveSegreNormalization

variable {K : Type*} [Field K]

/-- Rescaling all four Segre parameters by `c⁻¹` multiplies `segreVec r v` by `c ^ (|v| - 4)`. -/
theorem segreVec_div_const (r : Fin 4 → K) {c : K} (hc : c ≠ 0) (v : Vertex 4) :
    c ^ (weight v) * (c ^ 4)⁻¹ * segreVec r v = segreVec (fun i ↦ r i / c) v := by
  unfold segreVec
  have hcard : weight v + (Finset.univ.filter fun i : Fin 4 ↦ v i = false).card = 4 := by
    have h := weight_vertexComplement v
    rw [add_comm] at h
    simpa [weight, vertexComplement, Bool.not_eq_true'] using h
  have hprod : ∏ i : Fin 4, (if v i = false then r i / c else 1) =
      (∏ i : Fin 4, if v i = false then r i else 1) *
        (∏ i : Fin 4, if v i = false then c⁻¹ else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hprod]
  have hcinv : (∏ i : Fin 4, if v i = false then c⁻¹ else 1) =
      (c⁻¹) ^ (Finset.univ.filter fun i : Fin 4 ↦ v i = false).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hcinv, inv_pow]
  have h4 : c ^ 4 = c ^ weight v * c ^ (Finset.univ.filter fun i : Fin 4 ↦ v i = false).card := by
    rw [← pow_add, hcard]
  rw [h4, mul_inv]
  have hw : c ^ weight v ≠ 0 := pow_ne_zero _ hc
  have hf : c ^ (Finset.univ.filter fun i : Fin 4 ↦ v i = false).card ≠ 0 := pow_ne_zero _ hc
  field_simp [hw, hf]

/-- **Projective 3-torus 4D `Thm12Norm`**: every multiaffine `Consistent5` polynomial `P` of
arbitrary degree `d ≤ 16` over an infinite field `K` with `allDegDisc P ≠ 0` normalizes via
an explicit 6-level affine frame `(x, lam)` to a pair `(Plo, Pup)` with `Plo(0) = Pup(0) = 0`
and common Segre gradient `segreVec r` where **`r 3 = 1`**! -/
theorem exists_projSegrePair_of_allDegDisc_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0) :
    ∃ (x lam : Fin 6 → K) (cLo cUp : K) (r : Fin 4 → K),
      (∀ k, lam k ≠ 0) ∧ cLo ≠ 0 ∧ cUp ≠ 0 ∧ (∀ i, r i ≠ 0) ∧ r 3 = 1 ∧
      let scaleLo : Vertex 4 → K := fun v ↦
        lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩
      let scaleUp : Vertex 4 → K := fun v ↦
        lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩
      let Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
      let Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
      MvPolynomial.eval 0 Plo = 0 ∧ MvPolynomial.eval 0 Pup = 0 ∧
      ∀ v : Vertex 4,
        MvPolynomial.eval 0 (pderiv v Plo) = segreVec r v ∧
        MvPolynomial.eval 0 (pderiv v Pup) = segreVec r v := by
  obtain ⟨x, lam, cLo, cUp, r, hlam, hcLo, hcUp, hr, hP0, hQ0, hgrad⟩ :=
    exists_segrePair_of_allDegDisc_ne_zero hMA hc hΔ
  set c : K := r 3
  have hc0 : c ≠ 0 := hr 3
  let lam' : Fin 6 → K := fun k ↦ c ^ k.val * lam k
  let cLo' : K := (c ^ 4)⁻¹ * cLo
  let cUp' : K := (c ^ 5)⁻¹ * cUp
  let r' : Fin 4 → K := fun i ↦ r i / c
  refine ⟨x, lam', cLo', cUp', r',
    fun k ↦ mul_ne_zero (pow_ne_zero _ hc0) (hlam k),
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ hc0)) hcLo,
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ hc0)) hcUp,
    fun i ↦ div_ne_zero (hr i) hc0,
    div_self hc0, ?_, ?_, ?_⟩
  · rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute]
    have h0 : MvPolynomial.eval (layerProfileLower x) P = 0 := by
      rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute] at hP0
      simp only [Pi.zero_apply, mul_zero, zero_add] at hP0
      exact (mul_eq_zero.mp hP0).resolve_left hcLo
    simp only [Pi.zero_apply, mul_zero, zero_add, h0, mul_zero]
  · rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute]
    have h0 : MvPolynomial.eval (layerProfileUpper x) P = 0 := by
      rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute] at hQ0
      simp only [Pi.zero_apply, mul_zero, zero_add] at hQ0
      exact (mul_eq_zero.mp hQ0).resolve_left hcUp
    simp only [Pi.zero_apply, mul_zero, zero_add, h0, mul_zero]
  · intro v
    obtain ⟨hgl, hgu⟩ := hgrad v
    rw [pderiv_C_mul, pderiv_substitute_allDeg] at hgl hgu
    simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add] at hgl hgu
    constructor
    · rw [pderiv_C_mul, pderiv_substitute_allDeg]
      simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
        mul_zero, zero_add, lam', cLo']
      calc (c ^ 4)⁻¹ * cLo * (c ^ weight v *
              lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩ *
              MvPolynomial.eval (layerProfileLower x) (pderiv v P))
          = c ^ weight v * (c ^ 4)⁻¹ *
              (cLo * (lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩ *
                MvPolynomial.eval (layerProfileLower x) (pderiv v P))) := by ring
        _ = c ^ weight v * (c ^ 4)⁻¹ * segreVec r v := by rw [hgl]
        _ = segreVec r' v := segreVec_div_const r hc0 v
    · rw [pderiv_C_mul, pderiv_substitute_allDeg]
      simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
        mul_zero, zero_add, lam', cUp']
      have h5 : (c ^ 5)⁻¹ * c ^ (weight v + 1) = c ^ weight v * (c ^ 4)⁻¹ := by
        rw [pow_succ c 4, pow_succ c (weight v)]
        have hc4 : c ^ 4 ≠ 0 := pow_ne_zero _ hc0
        field_simp [hc0, hc4]
      calc (c ^ 5)⁻¹ * cUp * (c ^ (weight v + 1) *
              lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩ *
              MvPolynomial.eval (layerProfileUpper x) (pderiv v P))
          = (c ^ 5)⁻¹ * c ^ (weight v + 1) *
              (cUp * (lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩ *
                MvPolynomial.eval (layerProfileUpper x) (pderiv v P))) := by ring
        _ = c ^ weight v * (c ^ 4)⁻¹ * segreVec r v := by rw [hgu, h5]
        _ = segreVec r' v := segreVec_div_const r hc0 v

end ProjectiveSegreNormalization

/-! ## All-degree highest & lowest homogeneous scaling limit (`crossPoly4 = 0`) -/

section HomogScalingLimit

variable {K : Type*} [Field K]

/-- Evaluating `homogSqPart d P` at a scaled point `t • f` pulls out `t ^ d`. -/
theorem eval_homogSqPart_smul {P : MvPolynomial (Vertex 4) K} (d : ℕ) (t : K) (f : Vertex 4 → K) :
    MvPolynomial.eval (fun v ↦ t * f v) (homogSqPart d P) =
      t ^ d * MvPolynomial.eval f (homogSqPart d P) := by
  classical
  unfold homogSqPart
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  ring

theorem degreeOf_homogSqPart_le_one (d : ℕ) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (homogSqPart d P).degreeOf v ≤ 1 := by
  classical
  unfold homogSqPart
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ v _).trans (degreeOf_prod_X_le_one S v)

/-- For a multiaffine polynomial `P`, `homogSqPart k P = 0` whenever `k > P.totalDegree`. -/
theorem homogSqPart_eq_zero_of_totalDegree_lt {P : MvPolynomial (Vertex 4) K} {k : ℕ}
    (hk : P.totalDegree < k) : homogSqPart k P = 0 := by
  classical
  unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hc0 : P.coeff (sqExp S) = 0 := by
    by_contra hne
    have hle : (sqExp S).sum (fun _ e ↦ e) ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
    have hsum : (sqExp S).sum (fun _ e ↦ e) = S.card := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [sqExp_apply]
    omega
  simp [hc0]

/-- Univariate polynomial version of `homog4` at a fixed evaluation point. -/
private noncomputable def homog4U (Q : Finset (Vertex 4) → Polynomial K)
    (n d : Vertex 4 → Polynomial K) : Polynomial K :=
  ∑ S : Finset (Vertex 4), Q S * ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))

private theorem eval_homog4U (Q : Finset (Vertex 4) → Polynomial K)
    (n d : Vertex 4 → Polynomial K) (s : K)
    (P : (Vertex 4 → K) → K) (hQ : ∀ S, (Q S).eval s = P (boolVec4 S)) :
    (homog4U Q n d).eval s =
      homog4 P (fun v ↦ (n v).eval s) (fun v ↦ (d v).eval s) := by
  simp only [homog4U, homog4, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Algebra.algebraMap_self, RingHom.id_apply, hQ]

/-- If a polynomial family `P_s = ∑ k ∈ range 17, C (f k s) * H k` (with `f k ∈ K[X]`) satisfies
`crossPoly4 (polyFn (P_s)) i 0 = 0` for every `s ≠ 0` over an infinite field `K`, then at `s = 0`
we also have `crossPoly4 (polyFn (P_0)) i 0 = 0`! -/
theorem crossPoly4_eval_zero_of_polyFamily [Infinite K]
    (coeffPoly : Finset (Vertex 4) → Polynomial K)
    (P_at : K → MvPolynomial (Vertex 4) K)
    (hspec : ∀ (s : K) (S : Finset (Vertex 4)),
      polyFn (P_at s) (boolVec4 S) = (coeffPoly S).eval s)
    (hvan : ∀ s : K, s ≠ 0 → ∀ i : Fin 5, crossPoly4 (polyFn (P_at s)) i 0 = 0)
    (i : Fin 5) :
    crossPoly4 (polyFn (P_at 0)) i 0 = 0 := by
  classical
  -- Show `eval a (crossPoly4 (polyFn (P_at 0)) i 0) = 0` for every `a : InitialData 4 K`!
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
    one_ne_zero fun a _ ↦ ?_
  -- Construct explicit univariate polynomials in `s` tracking `lowerB4`, `lowerA4`, `upperB4`,
  -- `upperA4`, and `crossPoly4` evaluated at `a`!
  let lbU (j : Fin 5) : Polynomial K :=
    homog4U coeffPoly (fun v ↦ Polynomial.C (MvPolynomial.eval a (lowerVec4 0 j v))) (fun _ ↦ 1)
  let laU (j : Fin 5) : Polynomial K :=
    homog4U coeffPoly (fun v ↦ Polynomial.C (MvPolynomial.eval a (lowerVec4 1 j v))) (fun _ ↦ 1) -
      lbU j
  let uNU (c : Polynomial K) (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if hw : weight (Fin.insertNth k true v) < 4 then
      Polynomial.C (a ⟨Fin.insertNth k true v, hw⟩)
    else if weight (Fin.insertNth k true v) = 4 then
      -lbU (missCoord (Fin.insertNth k true v))
    else c
  let uDU (c : Polynomial K) (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if weight (Fin.insertNth k true v) < 4 then 1
    else if weight (Fin.insertNth k true v) = 4 then
      laU (missCoord (Fin.insertNth k true v))
    else c
  let ubU (k : Fin 5) : Polynomial K := homog4U coeffPoly (uNU 0 k) (uDU 1 k)
  let uaU (k : Fin 5) : Polynomial K := homog4U coeffPoly (uNU 1 k) (uDU 0 k)
  let crossU : Polynomial K := ubU i * uaU 0 - ubU 0 * uaU i
  have hev_lb (s : K) (j : Fin 5) :
      (lbU j).eval s = MvPolynomial.eval a (lowerB4 (polyFn (P_at s)) j) := by
    dsimp only [lbU]
    rw [eval_homog4U _ _ _ s (polyFn (P_at s)) (fun S ↦ (hspec s S).symm), lowerB4, eval_homog4]
    simp [Polynomial.eval_C]
  have hev_la (s : K) (j : Fin 5) :
      (laU j).eval s = MvPolynomial.eval a (lowerA4 (polyFn (P_at s)) j) := by
    dsimp only [laU]
    rw [Polynomial.eval_sub, hev_lb,
      eval_homog4U _ _ _ s (polyFn (P_at s)) (fun S ↦ (hspec s S).symm),
      lowerA4, map_sub, eval_homog4]
    simp [Polynomial.eval_C]
  have hev_uN (s : K) (c : K) (cP : Polynomial K) (hcP : cP.eval s = c)
      (k : Fin 5) (v : Vertex 4) :
      (uNU cP k v).eval s = MvPolynomial.eval a (upperN4 (polyFn (P_at s)) (C c) k v) := by
    dsimp only [uNU, upperN4]
    split_ifs with h1 h2
    · simp [Polynomial.eval_C]
    · rw [Polynomial.eval_neg, map_neg, hev_lb]
    · simpa [eval_C] using hcP
  have hev_uD (s : K) (c : K) (cP : Polynomial K) (hcP : cP.eval s = c)
      (k : Fin 5) (v : Vertex 4) :
      (uDU cP k v).eval s = MvPolynomial.eval a (upperD4 (polyFn (P_at s)) (C c) k v) := by
    dsimp only [uDU, upperD4]
    split_ifs with h1 h2
    · simp
    · exact hev_la s _
    · simpa [eval_C] using hcP
  have hev_ub (s : K) (k : Fin 5) :
      (ubU k).eval s = MvPolynomial.eval a (upperB4 (polyFn (P_at s)) k) := by
    dsimp only [ubU]
    rw [eval_homog4U _ _ _ s (polyFn (P_at s)) (fun S ↦ (hspec s S).symm), upperB4, eval_homog4]
    congr 1
    · funext v; simpa using hev_uN s 0 0 (Polynomial.eval_zero) k v
    · funext v; simpa using hev_uD s 1 1 (Polynomial.eval_one) k v
  have hev_ua (s : K) (k : Fin 5) :
      (uaU k).eval s = MvPolynomial.eval a (upperA4 (polyFn (P_at s)) k) := by
    dsimp only [uaU]
    rw [eval_homog4U _ _ _ s (polyFn (P_at s)) (fun S ↦ (hspec s S).symm), upperA4, eval_homog4]
    congr 1
    · funext v; simpa using hev_uN s 1 1 (Polynomial.eval_one) k v
    · funext v; simpa using hev_uD s 0 0 (Polynomial.eval_zero) k v
  have hev_cross (s : K) :
      crossU.eval s = MvPolynomial.eval a (crossPoly4 (polyFn (P_at s)) i 0) := by
    simp only [crossU, crossPoly4, Polynomial.eval_sub, Polynomial.eval_mul, map_sub, map_mul,
      hev_ub, hev_ua]
  -- `crossU.eval s = 0` for all `s ≠ 0`; since `K` is infinite, `crossU = 0`!
  have hcrossU0 : crossU = 0 := by
    by_contra hne
    have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have hsub : ({0}ᶜ : Set K) ⊆ (crossU.roots.toFinset : Set K) := by
      intro s hs
      have hs0 : s ≠ 0 := hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        hev_cross, hvan s hs0 i, map_zero]
    exact hinf ((crossU.roots.toFinset.finite_toSet).subset hsub)
  rw [← hev_cross 0, hcrossU0, Polynomial.eval_zero]

/-- Nonzero uniform scaling `P_t = C c * substitute (fun _ ↦ t) 0 P` preserves `crossPoly4 = 0`. -/
private theorem crossPoly4_scale_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hIrr : Irreducible P) (hc : Consistent5 (polyFn P))
    {t c : K} (ht : t ≠ 0) (hcnz : c ≠ 0) (i : Fin 5) :
    crossPoly4 (polyFn (C c * AffineCubeConjugacy.substitute (fun _ ↦ t) 0 P)) i 0 = 0 := by
  let Q := C c * AffineCubeConjugacy.substitute (fun _ ↦ t) 0 P
  have hQMA : IsMultiAffine Q :=
    isMultiAffine_C_mul c fun v ↦ by
      rw [degreeOf_substitute_eq_allDeg (fun _ ↦ t) 0 (fun _ ↦ ht)]; exact hMA v
  have hQIrr : Irreducible Q := by
    have h1 : Irreducible (AffineCubeConjugacy.substitute (fun _ ↦ t) 0 P) :=
      hIrr.map (affineSubstEquiv (fun _ ↦ t) 0 (fun _ ↦ ht)).toMulEquiv
    have hu : Associated Q (AffineCubeConjugacy.substitute (fun _ ↦ t) 0 P) := by
      refine ⟨Units.map C.toMonoidHom (Units.mk0 c⁻¹ (inv_ne_zero hcnz)), ?_⟩
      show Q * C c⁻¹ = AffineCubeConjugacy.substitute (fun _ ↦ t) 0 P
      dsimp only [Q]
      rw [mul_comm (C c), mul_assoc, ← map_mul, mul_inv_cancel₀ hcnz, map_one, mul_one]
    exact hu.irreducible_iff.mpr h1
  have hQcons : Consistent5 (polyFn Q) := by
    apply consistent5_C_mul hcnz
    exact AffineCubeConjugacy.consistent5_of_face_affine
      (fun _ ↦ t) 0 (fun _ _ ↦ 1) (fun _ ↦ ht) (fun _ _ ↦ one_ne_zero)
      (fun _ _ f ↦ by simp [polyFn, AffineCubeConjugacy.eval_substitute]) hc
  have hGA := genericAgree4_of_consistent5_of_irreducible_any_support hQMA hQIrr hQcons
  exact ((genericAgree4_iff (multiAffine4_polyFn hQMA)).mp hGA).2 i

/-- **All-degree Highest Homogeneous Part Theorem**: for ANY irreducible multiaffine
`Consistent5` polynomial `P` of arbitrary degree `d = P.totalDegree ≤ 16` over an infinite
field `K`, its top-degree homogeneous part `homogSqPart P.totalDegree P` satisfies
`crossPoly4 = 0` on all 5 faces! -/
theorem crossPoly4_topHomog_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hIrr : Irreducible P) (hc : Consistent5 (polyFn P)) (i : Fin 5) :
    crossPoly4 (polyFn (homogSqPart P.totalDegree P)) i 0 = 0 := by
  classical
  set d := P.totalDegree
  let P_at : K → MvPolynomial (Vertex 4) K := fun s ↦
    ∑ k ∈ Finset.range (d + 1), C (s ^ (d - k)) * homogSqPart k P
  let coeffPoly : Finset (Vertex 4) → Polynomial K := fun S ↦
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.X ^ (d - k) * Polynomial.C (MvPolynomial.eval (boolVec4 S) (homogSqPart k P))
  have hspec : ∀ (s : K) (S : Finset (Vertex 4)),
      polyFn (P_at s) (boolVec4 S) = (coeffPoly S).eval s := by
    intro s S
    simp only [polyFn, P_at, coeffPoly, map_sum, map_mul, eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hPat0 : P_at 0 = homogSqPart d P := by
    dsimp only [P_at]
    rw [Finset.sum_eq_single d]
    · simp
    · intro k hk hkd
      have hlt : k < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
      have hpos : d - k ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hPats : ∀ s : K, s ≠ 0 →
      P_at s = C (s ^ d) * AffineCubeConjugacy.substitute (fun _ ↦ s⁻¹) 0 P := by
    intro s hs
    have hQMA1 : IsMultiAffine (P_at s) := fun v ↦
      (degreeOf_sum_le v _ _).trans (Finset.sup_le fun k _ ↦
        (degreeOf_C_mul_le _ v _).trans (degreeOf_homogSqPart_le_one k P v))
    have hQMA2 : IsMultiAffine (C (s ^ d) * AffineCubeConjugacy.substitute (fun _ ↦ s⁻¹) 0 P) :=
      isMultiAffine_C_mul _ fun v ↦ by
        rw [degreeOf_substitute_eq_allDeg (fun _ ↦ s⁻¹) 0 (fun _ ↦ inv_ne_zero hs)]; exact hMA v
    -- Compare evaluations on all `f : Vertex 4 → K` (infinite field!)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
    rw [map_sub]
    suffices hev : MvPolynomial.eval f (P_at s) =
        MvPolynomial.eval f (C (s ^ d) * AffineCubeConjugacy.substitute (fun _ ↦ s⁻¹) 0 P) by
      rw [hev, sub_self]
    rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute]
    simp only [Pi.zero_apply, add_zero]
    conv_rhs => rw [← sum_homogSqPart_of_multiaffine hMA]
    have hcard : Fintype.card (Vertex 4) + 1 = 17 := by decide
    rw [hcard]
    conv_rhs => rw [map_sum, Finset.mul_sum]
    have hd16 : d ≤ 16 := totalDegree_le_sixteen_of_isMultiAffine hMA
    have hsplit : ∑ k ∈ Finset.range 17,
        s ^ d * MvPolynomial.eval (fun v ↦ s⁻¹ * f v) (homogSqPart k P) =
        ∑ k ∈ Finset.range (d + 1),
        s ^ d * MvPolynomial.eval (fun v ↦ s⁻¹ * f v) (homogSqPart k P) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      have hgt : d < k := by
        rw [Finset.mem_range] at hk hnot; omega
      rw [homogSqPart_eq_zero_of_totalDegree_lt hgt, map_zero, mul_zero]
    rw [hsplit]
    dsimp only [P_at]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, eval_C, eval_homogSqPart_smul, inv_pow]
    have hpow : s ^ d * (s ^ k)⁻¹ = s ^ (d - k) := by
      rw [show s ^ d = s ^ (d - k) * s ^ k by rw [← pow_add, Nat.sub_add_cancel hkd]]
      have hsk : s ^ k ≠ 0 := pow_ne_zero k hs
      field_simp [hsk]
    linear_combination MvPolynomial.eval f (homogSqPart k P) * hpow.symm
  rw [← hPat0]
  refine crossPoly4_eval_zero_of_polyFamily coeffPoly P_at hspec (fun s hs j ↦ ?_) i
  rw [hPats s hs]
  exact crossPoly4_scale_eq_zero hMA hIrr hc (inv_ne_zero hs) (pow_ne_zero d hs) j

/-- **All-degree Lowest Homogeneous Part Theorem**: if an irreducible multiaffine `Consistent5`
polynomial `P` over an infinite field `K` vanishes up to degree `m - 1` (`∀ k < m, homogSqPart k P = 0`),
then its lowest homogeneous part `homogSqPart m P` satisfies `crossPoly4 = 0` on all 5 faces! -/
theorem crossPoly4_lowHomog_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hIrr : Irreducible P) (hc : Consistent5 (polyFn P))
    {m : ℕ} (hm : m ≤ 16) (hlow : ∀ k < m, homogSqPart k P = 0) (i : Fin 5) :
    crossPoly4 (polyFn (homogSqPart m P)) i 0 = 0 := by
  classical
  let P_at : K → MvPolynomial (Vertex 4) K := fun s ↦
    ∑ k ∈ Finset.Ico m 17, C (s ^ (k - m)) * homogSqPart k P
  let coeffPoly : Finset (Vertex 4) → Polynomial K := fun S ↦
    ∑ k ∈ Finset.Ico m 17,
      Polynomial.X ^ (k - m) * Polynomial.C (MvPolynomial.eval (boolVec4 S) (homogSqPart k P))
  have hspec : ∀ (s : K) (S : Finset (Vertex 4)),
      polyFn (P_at s) (boolVec4 S) = (coeffPoly S).eval s := by
    intro s S
    simp only [polyFn, P_at, coeffPoly, map_sum, map_mul, eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hPat0 : P_at 0 = homogSqPart m P := by
    dsimp only [P_at]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k hk hkm
      have hge : m ≤ k := (Finset.mem_Ico.mp hk).1
      have hpos : k - m ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hnot
  have hPats : ∀ s : K, s ≠ 0 →
      P_at s = C ((s ^ m)⁻¹) * AffineCubeConjugacy.substitute (fun _ ↦ s) 0 P := by
    intro s hs
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
    rw [map_sub]
    suffices hev : MvPolynomial.eval f (P_at s) =
        MvPolynomial.eval f (C ((s ^ m)⁻¹) * AffineCubeConjugacy.substitute (fun _ ↦ s) 0 P) by
      rw [hev, sub_self]
    rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute]
    simp only [Pi.zero_apply, add_zero]
    conv_rhs => rw [← sum_homogSqPart_of_multiaffine hMA]
    have hcard : Fintype.card (Vertex 4) + 1 = 17 := by decide
    rw [hcard]
    conv_rhs => rw [map_sum, Finset.mul_sum]
    have hsplit : ∑ k ∈ Finset.range 17,
        (s ^ m)⁻¹ * MvPolynomial.eval (fun v ↦ s * f v) (homogSqPart k P) =
        ∑ k ∈ Finset.Ico m 17,
        (s ^ m)⁻¹ * MvPolynomial.eval (fun v ↦ s * f v) (homogSqPart k P) := by
      symm
      refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        fun k hk hnot ↦ ?_
      have hlt : k < m := by
        rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot; omega
      rw [hlow k hlt, map_zero, mul_zero]
    rw [hsplit]
    dsimp only [P_at]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
    rw [map_mul, eval_C, eval_homogSqPart_smul]
    have hpow : (s ^ m)⁻¹ * s ^ k = s ^ (k - m) := by
      rw [show s ^ k = s ^ m * s ^ (k - m) by rw [← pow_add, Nat.add_sub_cancel' hkm]]
      have hsm : s ^ m ≠ 0 := pow_ne_zero m hs
      field_simp [hsm]
    linear_combination MvPolynomial.eval f (homogSqPart k P) * hpow.symm
  rw [← hPat0]
  refine crossPoly4_eval_zero_of_polyFamily coeffPoly P_at hspec (fun s hs j ↦ ?_) i
  rw [hPats s hs]
  exact crossPoly4_scale_eq_zero hMA hIrr hc hs (inv_ne_zero (pow_ne_zero m hs)) j

/-- Corollary: if the highest homogeneous part `homogSqPart P.totalDegree P` has `regPoly4 ≠ 0`,
then it satisfies original `Consistent5`! -/
theorem consistent5_topHomog_of_regPoly4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hIrr : Irreducible P) (hc : Consistent5 (polyFn P))
    (hreg : regPoly4 (polyFn (homogSqPart P.totalDegree P)) ≠ 0) :
    Consistent5 (polyFn (homogSqPart P.totalDegree P)) := by
  have hQMA := multiAffine4_polyFn (degreeOf_homogSqPart_le_one P.totalDegree P)
  exact consistent5_of_genericAgree4 hQMA
    ((genericAgree4_iff hQMA).mpr ⟨hreg, crossPoly4_topHomog_eq_zero hMA hIrr hc⟩)

/-- Corollary: if the lowest homogeneous part `homogSqPart m P` has `regPoly4 ≠ 0`,
then it satisfies original `Consistent5`! -/
theorem consistent5_lowHomog_of_regPoly4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hIrr : Irreducible P) (hc : Consistent5 (polyFn P))
    {m : ℕ} (hm : m ≤ 16) (hlow : ∀ k < m, homogSqPart k P = 0)
    (hreg : regPoly4 (polyFn (homogSqPart m P)) ≠ 0) :
    Consistent5 (polyFn (homogSqPart m P)) := by
  have hQMA := multiAffine4_polyFn (degreeOf_homogSqPart_le_one m P)
  exact consistent5_of_genericAgree4 hQMA
    ((genericAgree4_iff hQMA).mpr ⟨hreg, crossPoly4_lowHomog_eq_zero hMA hIrr hc hm hlow⟩)

end HomogScalingLimit

end IntegrableSystems.BHCC.GlobalO1
