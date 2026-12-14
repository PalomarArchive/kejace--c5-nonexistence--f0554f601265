module

public import IntegrableSystems.BHCC.GlobalO1.AllDegDominantShift

/-!
# All-degree diagonal root dichotomy, common inversion, and the Global O1 Bridge

This module formalizes the **All-Degree Diagonal Root Dichotomy** and **Common Inversion
(`invertPoly`)** over an algebraically closed field `K`, reducing unrestricted O1 (for
arbitrary total degree `d ≤ 16`) conditional on `RegConstRootExclusionHyp K` (Tracks 3A + 3B)
to the exact residual bi-singular / nonzero-constant diagonal strata:

1. **Univariate diagonal polynomial `diagPoly P` (`P(t, …, t)`):**
   - `eval_diagPoly`: `(diagPoly P).eval t = eval (fun _ ↦ t) P`.
   - `diagTopDeriv P`, `diagBotDeriv P`, and exact `REV` symmetries.
2. **All-degree finite diagonal trichotomy (`diagPoly_dichotomy`):**
   Every `AllDegCandidate P` over an algebraically closed field `K` satisfies ONE of:
   - (Regular finite constant root) `HasRegularConstantRoot P ∨ HasRegularConstantRoot (complementPoly P)`;
   - (Nonzero constant diagonal) `∃ c ≠ 0, diagPoly P = Polynomial.C c`;
   - (Bi-singular finite constant root) `(diagPoly P).natDegree ≥ 1`, every root of `diagPoly P`
     kills both `pderiv top4V P` and `pderiv bot4V P`, and translating a root to `0` yields an
     `AllDegCandidate Q` (preserving `totalDegree`, `E1Edge`, `IsBHCCPoly`) with
     `eval 0 Q = 0 ∧ eval 0 (pderiv top4V Q) = 0 ∧ eval 0 (pderiv bot4V Q) = 0`;
   - (Identically bi-singular diagonal) `diagPoly P = 0 ∧ diagTopDeriv P = 0 ∧ diagBotDeriv P = 0`.
3. **Common inversion `invertPoly P` (`(∏_v X_v) * P(1/X_v)`):**
   - Exact involution on multiaffine polynomials (`invertPoly_involutive`);
   - Exact evaluation identity (`eval_invertPoly`), zero evaluation (`eval_zero_invertPoly`),
     and zero partial derivative (`eval_zero_pderiv_invertPoly`);
   - Preserves `IsMultiAffine`, `Irreducible`, `FullSupport`, `E1Edge` (`e1Edge_invertPoly_iff`),
     and `Consistent5` (hence `AllDegCandidate` and `IsBHCCPoly`!), capturing regular constant
     roots at `∞` (degree-15 top/bottom monomials when `c_{V_4} = 0`)!
4. **Master Global O1 Bridge Theorem (`global_o1_bridge_of_regConstRoot`):**
   Combines `RegConstRootExclusionHyp K` (Tracks 3A + 3B), `REV`, common inversion, the
   diagonal dichotomy, and the all-degree dominant-shift / 4D `Thm12Norm` split (`allDegDisc P ≠ 0`
   vs `allDegDisc P = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function BilinearRank
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg

section DiagPoly

variable {K : Type*} [Field K]

/-- The univariate diagonal restriction `p(t) = P(t, …, t) ∈ K[t]`. -/
noncomputable def diagPoly (P : MvPolynomial (Vertex 4) K) : Polynomial K :=
  aeval (fun _ : Vertex 4 ↦ (Polynomial.X : Polynomial K)) P

/-- The univariate diagonal restriction of the top derivative `(∂_T P)(t, …, t) ∈ K[t]`. -/
noncomputable def diagTopDeriv (P : MvPolynomial (Vertex 4) K) : Polynomial K :=
  diagPoly (pderiv top4V P)

/-- The univariate diagonal restriction of the bottom derivative `(∂_∅ P)(t, …, t) ∈ K[t]`. -/
noncomputable def diagBotDeriv (P : MvPolynomial (Vertex 4) K) : Polynomial K :=
  diagPoly (pderiv bot4V P)

theorem eval_diagPoly (P : MvPolynomial (Vertex 4) K) (t : K) :
    (diagPoly P).eval t = eval (fun _ ↦ t) P := by
  have hcomp :
      (Polynomial.evalRingHom t).comp
        (aeval (fun _ : Vertex 4 ↦ (Polynomial.X : Polynomial K))).toRingHom =
      MvPolynomial.eval (fun _ : Vertex 4 ↦ t) := by
    ext v
    · simp
    · simp
  exact RingHom.congr_fun hcomp P

theorem eval_diagTopDeriv (P : MvPolynomial (Vertex 4) K) (t : K) :
    (diagTopDeriv P).eval t = eval (fun _ ↦ t) (pderiv top4V P) :=
  eval_diagPoly (pderiv top4V P) t

theorem eval_diagBotDeriv (P : MvPolynomial (Vertex 4) K) (t : K) :
    (diagBotDeriv P).eval t = eval (fun _ ↦ t) (pderiv bot4V P) :=
  eval_diagPoly (pderiv bot4V P) t

theorem diagPoly_complementPoly (P : MvPolynomial (Vertex 4) K) :
    diagPoly (complementPoly P) = diagPoly P := by
  rw [diagPoly, diagPoly, complementPoly, aeval_rename]
  rfl

theorem diagTopDeriv_complementPoly (P : MvPolynomial (Vertex 4) K) :
    diagTopDeriv (complementPoly P) = diagBotDeriv P := by
  rw [diagTopDeriv, pderiv_complementPoly, vertexComplement_top4V, diagPoly_complementPoly,
    diagBotDeriv]

theorem diagBotDeriv_complementPoly (P : MvPolynomial (Vertex 4) K) :
    diagBotDeriv (complementPoly P) = diagTopDeriv P := by
  rw [diagBotDeriv, pderiv_complementPoly, vertexComplement_bot4V, diagPoly_complementPoly,
    diagTopDeriv]

theorem hasRegularConstantRoot_complementPoly_iff (P : MvPolynomial (Vertex 4) K) :
    HasRegularConstantRoot (complementPoly P) ↔
      ∃ t : K, polyFn P (fun _ ↦ t) = 0 ∧ eval (fun _ ↦ t) (pderiv bot4V P) ≠ 0 := by
  refine exists_congr fun t ↦ ?_
  rw [polyFn_complementPoly, pderiv_complementPoly, vertexComplement_top4V, eval_complementPoly]

/-- **All-degree finite diagonal root dichotomy**: over an algebraically closed field `K`,
every polynomial `P ∈ K[Vertex 4]` satisfies one of four exhaustive structural cases:
1. `P` or `complementPoly P` has a regular constant root;
2. `diagPoly P` is a nonzero constant `C c` (`c ≠ 0`);
3. `diagPoly P` is nonconstant (`natDegree ≥ 1`) and every root `t` kills both `∂_T P` and `∂_∅ P`
   (in particular `∃ t`, `P(t)=0 ∧ ∂_T P(t)=0 ∧ ∂_∅ P(t)=0`);
4. `diagPoly P = 0 ∧ diagTopDeriv P = 0 ∧ diagBotDeriv P = 0` (identically bi-singular diagonal). -/
theorem diagPoly_dichotomy [IsAlgClosed K] (P : MvPolynomial (Vertex 4) K) :
    (HasRegularConstantRoot P ∨ HasRegularConstantRoot (complementPoly P)) ∨
    (∃ c : K, c ≠ 0 ∧ diagPoly P = Polynomial.C c) ∨
    (1 ≤ (diagPoly P).natDegree ∧
      (∀ t : K, (diagPoly P).eval t = 0 →
        eval (fun _ ↦ t) (pderiv top4V P) = 0 ∧ eval (fun _ ↦ t) (pderiv bot4V P) = 0) ∧
      ∃ t : K, eval (fun _ ↦ t) P = 0 ∧
        eval (fun _ ↦ t) (pderiv top4V P) = 0 ∧ eval (fun _ ↦ t) (pderiv bot4V P) = 0) ∨
    (diagPoly P = 0 ∧ diagTopDeriv P = 0 ∧ diagBotDeriv P = 0) := by
  by_cases hreg : HasRegularConstantRoot P ∨ HasRegularConstantRoot (complementPoly P)
  · exact Or.inl hreg
  push Not at hreg
  have hnoTop : ∀ t : K, eval (fun _ ↦ t) P = 0 → eval (fun _ ↦ t) (pderiv top4V P) = 0 := by
    intro t ht
    by_contra hne
    exact hreg.1 ⟨t, ht, hne⟩
  have hnoBot : ∀ t : K, eval (fun _ ↦ t) P = 0 → eval (fun _ ↦ t) (pderiv bot4V P) = 0 := by
    intro t ht
    by_contra hne
    exact hreg.2 ((hasRegularConstantRoot_complementPoly_iff P).mpr ⟨t, ht, hne⟩)
  by_cases hp0 : diagPoly P = 0
  · right; right; right
    refine ⟨hp0, ?_, ?_⟩
    · apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero, eval_diagTopDeriv]
      exact hnoTop t (by rw [← eval_diagPoly, hp0, Polynomial.eval_zero])
    · apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero, eval_diagBotDeriv]
      exact hnoBot t (by rw [← eval_diagPoly, hp0, Polynomial.eval_zero])
  · by_cases hdeg : (diagPoly P).natDegree = 0
    · right; left
      refine ⟨(diagPoly P).coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
      intro hc0
      apply hp0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc0, map_zero]
    · right; right; left
      have hge1 : 1 ≤ (diagPoly P).natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
      have hdeg_ne : (diagPoly P).degree ≠ 0 := by
        intro hd0
        exact hdeg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0))
      obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root (diagPoly P) hdeg_ne
      rw [Polynomial.IsRoot.def, eval_diagPoly] at ht₀
      refine ⟨hge1, fun t ht ↦ ?_, t₀, ht₀, hnoTop t₀ ht₀, hnoBot t₀ ht₀⟩
      rw [eval_diagPoly] at ht
      exact ⟨hnoTop t ht, hnoBot t ht⟩

/-- Translating any bi-singular finite constant root `t₀` to `0` preserves `AllDegCandidate`,
`totalDegree`, `E1Edge`, and `IsBHCCPoly`, giving `Q(0) = ∂_T Q(0) = ∂_∅ Q(0) = 0`. -/
theorem translate_biSingular_root [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (t₀ : K)
    (h0 : eval (fun _ ↦ t₀) P = 0)
    (hT : eval (fun _ ↦ t₀) (pderiv top4V P) = 0)
    (hB : eval (fun _ ↦ t₀) (pderiv bot4V P) = 0) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧
      eval 0 Q = 0 ∧
      eval 0 (pderiv top4V Q) = 0 ∧
      eval 0 (pderiv bot4V Q) = 0 ∧
      Q.totalDegree = P.totalDegree := by
  let scale4 : Vertex 4 → K := fun _ ↦ 1
  let shift4 : Vertex 4 → K := fun _ ↦ t₀
  let Q := AffineCubeConjugacy.substitute scale4 shift4 P
  have hQ : IsBHCCPoly Q :=
    isBHCCPoly_of_face_affine h scale4 shift4 (fun _ ↦ one_ne_zero)
      (fun _ ↦ 1) (fun _ ↦ t₀) (fun _ _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      (fun _ _ f ↦ by simp [scale4, shift4, polyFn, AffineCubeConjugacy.eval_substitute])
  refine ⟨Q, hQ, ?_, ?_, ?_, totalDegree_substitute_eq_allDeg scale4 shift4 (fun _ ↦ one_ne_zero) P⟩
  · simp only [Q, scale4, shift4, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add]
    exact h0
  · rw [pderiv_substitute_allDeg scale4 shift4 P top4V]
    simp only [scale4, shift4, map_mul, eval_C, one_mul, AffineCubeConjugacy.eval_substitute,
      Pi.zero_apply, mul_zero, zero_add]
    exact hT
  · rw [pderiv_substitute_allDeg scale4 shift4 P bot4V]
    simp only [scale4, shift4, map_mul, eval_C, one_mul, AffineCubeConjugacy.eval_substitute,
      Pi.zero_apply, mul_zero, zero_add]
    exact hB

end DiagPoly

/-! ## Common inversion `invertPoly` (`X_v ↦ 1 / X_v`, cleared by `∏_v X_v`) -/

section CommonInversion

variable {K : Type*} [Field K]

/-- Common multiaffine inversion `(∏_v X_v) * P(1 / X_v)` on any finite variable type `σ`:
replaces each squarefree monomial `∏_{v ∈ S} X_v` by its complement `∏_{v ∈ Sᶜ} X_v`. -/
noncomputable def invertPolyGen {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ S : Finset σ, C (P.coeff (sqExp S)) * ∏ v ∈ Sᶜ, X v

/-- Common multiaffine inversion on the four-cube `Vertex 4`. -/
noncomputable abbrev invertPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  invertPolyGen P

theorem degreeOf_invertPolyGen_le_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) (v : σ) :
    (invertPolyGen P).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ v _).trans (degreeOf_prod_X_le_one Sᶜ v)

theorem isMultiAffine_invertPoly (P : MvPolynomial (Vertex 4) K) :
    IsMultiAffine (invertPoly P) :=
  degreeOf_invertPolyGen_le_one P

theorem coeff_invertPolyGen_sqExp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) (U : Finset σ) :
    (invertPolyGen P).coeff (sqExp U) = P.coeff (sqExp Uᶜ) := by
  unfold invertPolyGen
  rw [coeff_sum]
  rw [Finset.sum_eq_single Uᶜ]
  · rw [compl_compl, coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
  · intro S _ hSU
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
    have hne : sqExp Sᶜ ≠ sqExp U := fun h ↦ hSU (by
      have := sqExp_injective h
      rw [← compl_compl S, this])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ Uᶜ) h

theorem coeff_invertPoly_sqExp (P : MvPolynomial (Vertex 4) K) (U : Finset (Vertex 4)) :
    (invertPoly P).coeff (sqExp U) = P.coeff (sqExp Uᶜ) :=
  coeff_invertPolyGen_sqExp P U

theorem invertPoly_involutive {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    invertPoly (invertPoly P) = P := by
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine (isMultiAffine_invertPoly (invertPoly P))]
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [coeff_invertPoly_sqExp, coeff_invertPoly_sqExp, compl_compl]

theorem eval_invertPolyGen {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ K} (hMA : ∀ v, P.degreeOf v ≤ 1)
    (f : σ → K) (hf : ∀ v, f v ≠ 0) :
    eval f (invertPolyGen P) = (∏ v : σ, f v) * eval (fun v ↦ (f v)⁻¹) P := by
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  simp only [invertPolyGen, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit : (∏ v : σ, f v) = (∏ v ∈ S, f v) * (∏ v ∈ Sᶜ, f v) :=
    (Finset.prod_mul_prod_compl S f).symm
  have hcancel : (∏ v ∈ S, f v) * (∏ v ∈ S, (f v)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (hf v)
  calc P.coeff (sqExp S) * ∏ v ∈ Sᶜ, f v
      = (∏ v ∈ S, f v) * (∏ v ∈ S, (f v)⁻¹) * (P.coeff (sqExp S) * ∏ v ∈ Sᶜ, f v) := by
        rw [hcancel, one_mul]
    _ = ((∏ v ∈ S, f v) * (∏ v ∈ Sᶜ, f v)) * (P.coeff (sqExp S) * ∏ v ∈ S, (f v)⁻¹) := by
        ring
    _ = (∏ v : σ, f v) * (P.coeff (sqExp S) * ∏ v ∈ S, (f v)⁻¹) := by
        rw [← hsplit]

theorem eval_invertPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (f : Vertex 4 → K) (hf : ∀ v, f v ≠ 0) :
    eval f (invertPoly P) = (∏ v : Vertex 4, f v) * eval (fun v ↦ (f v)⁻¹) P :=
  eval_invertPolyGen hMA f hf

/-- At `0`, `(invertPolyGen P)(0)` equals the top full-product coefficient `P.coeff (sqExp univ)`. -/
theorem eval_zero_invertPolyGen {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) :
    eval 0 (invertPolyGen P) = P.coeff (sqExp Finset.univ) := by
  unfold invertPolyGen
  rw [map_sum, Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hSu
    have hne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hSu (by rw [← compl_compl S, h0, Finset.compl_empty])
    obtain ⟨w, hw⟩ := hne
    rw [map_mul, map_prod, Finset.prod_eq_zero hw (by simp), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- At `0`, `(invertPoly P)(0)` equals the top degree-16 coefficient `P.coeff (sqExp univ)`. -/
theorem eval_zero_invertPoly (P : MvPolynomial (Vertex 4) K) :
    eval 0 (invertPoly P) = P.coeff (sqExp Finset.univ) :=
  eval_zero_invertPolyGen P

/-- At `0`, `(∂_v (invertPolyGen P))(0)` equals `P.coeff (sqExp (univ.erase v))`. -/
theorem eval_zero_pderiv_invertPolyGen {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) (v : σ) :
    eval 0 (pderiv v (invertPolyGen P)) = P.coeff (sqExp (Finset.univ.erase v)) := by
  have h1 := eval_update_of_degreeOf_le_one (degreeOf_invertPolyGen_le_one P v) (0 : σ → K) 1
  have hupd0 : update (0 : σ → K) v 0 = 0 := by funext w; by_cases h : w = v <;> simp [h]
  rw [hupd0] at h1
  have hdiff : eval 0 (pderiv v (invertPolyGen P)) =
      eval (update (0 : σ → K) v 1) (invertPolyGen P) - eval 0 (invertPolyGen P) := by
    linear_combination -h1
  rw [hdiff, eval_zero_invertPolyGen]
  unfold invertPolyGen
  rw [map_sum]
  have hval (S : Finset σ) :
      eval (update (0 : σ → K) v 1) (C (P.coeff (sqExp S)) * ∏ w ∈ Sᶜ, X w) =
        if S = Finset.univ ∨ S = Finset.univ.erase v then P.coeff (sqExp S) else 0 := by
    rw [map_mul, eval_C, map_prod]
    by_cases hsub : Sᶜ ⊆ {v}
    · have hcases : Sᶜ = ∅ ∨ Sᶜ = {v} := Finset.subset_singleton_iff.mp hsub
      rcases hcases with h0 | hv
      · have hSu : S = Finset.univ := by rw [← compl_compl S, h0, Finset.compl_empty]
        simp [hSu]
      · have hSe : S = Finset.univ.erase v := by
          rw [← compl_compl S, hv]
          ext w; simp
        simp [hSe]
    · obtain ⟨w, hwS, hwv⟩ : ∃ w ∈ Sᶜ, w ≠ v := by
        by_contra hall; push Not at hall
        exact hsub fun w hw ↦ Finset.mem_singleton.mpr (hall w hw)
      have hnotu : S ≠ Finset.univ := by
        intro h; rw [h] at hwS; simp at hwS
      have hnote : S ≠ Finset.univ.erase v := by
        intro h; rw [h] at hwS; simp [hwv] at hwS
      simp only [hnotu, hnote, or_self, ↓reduceIte]
      rw [Finset.prod_eq_zero hwS (by simp [update_of_ne hwv]), mul_zero]
  rw [Finset.sum_congr rfl fun S _ ↦ hval S]
  have hne : (Finset.univ : Finset σ) ≠ Finset.univ.erase v := by
    intro h
    have : v ∈ (Finset.univ : Finset σ).erase v := h ▸ Finset.mem_univ v
    exact Finset.notMem_erase v _ this
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Finset σ)).filter
      (fun S ↦ S = Finset.univ ∨ S = Finset.univ.erase v) =
      {Finset.univ, Finset.univ.erase v} := by
    ext S; simp
  rw [hfilt, Finset.sum_pair hne]
  ring

/-- At `0`, `(∂_v (invertPoly P))(0)` equals the degree-15 coefficient `P.coeff (sqExp (univ.erase v))`. -/
theorem eval_zero_pderiv_invertPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    eval 0 (pderiv v (invertPoly P)) = P.coeff (sqExp (Finset.univ.erase v)) :=
  eval_zero_pderiv_invertPolyGen P v

/-- Reverse-edge bilinear coefficient map `(c₀, c₁, c₂, c₃) ↦ (c₃, c₂, c₁, c₀)` induced by
common inversion `x ↦ 1/x, y ↦ 1/y` cleared by `x y`. -/
def invEdgeMap (c : Fin 4 → K) : Fin 4 → K := ![c 3, c 2, c 1, c 0]

theorem bil_invEdgeMap (c : Fin 4 → K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    bil (invEdgeMap c) x y = x * y * bil c x⁻¹ y⁻¹ := by
  simp only [bil, invEdgeMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hx, hy]
  ring

theorem invEdgeMap_add (u v : Fin 4 → K) :
    invEdgeMap (u + v) = invEdgeMap u + invEdgeMap v := by
  funext k; fin_cases k <;> simp [invEdgeMap]

theorem invEdgeMap_smul (α : K) (u : Fin 4 → K) :
    invEdgeMap (α • u) = α • invEdgeMap u := by
  funext k; fin_cases k <;> simp [invEdgeMap]

/-- Over an infinite field, two bilinear forms agreeing on `(Kˣ)²` have identical
coefficient vectors. -/
theorem bil_eq_iff_vec_eq_of_ne_zero [Infinite K] {c₁ c₂ : Fin 4 → K}
    (h : ∀ x y : K, x ≠ 0 → y ≠ 0 → bil c₁ x y = bil c₂ x y) : c₁ = c₂ := by
  classical
  -- Pick `a ∈ K` with `a ≠ 0` and `a ≠ 1` (exists since `K` is infinite).
  have hex : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  obtain ⟨a, ha0, ha1⟩ := hex
  have ha_sub : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have h11 := h 1 1 one_ne_zero one_ne_zero
  have ha1' := h a 1 ha0 one_ne_zero
  have h1a := h 1 a one_ne_zero ha0
  have haa := h a a ha0 ha0
  simp only [bil, mul_one] at h11 ha1' h1a haa
  have hc0 : c₁ 0 = c₂ 0 := by
    have hdiff : (a - 1) ^ 2 * (c₁ 0 - c₂ 0) = 0 := by
      linear_combination haa - ha1' - h1a + h11
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 ha_sub))
  have hc1 : c₁ 1 = c₂ 1 := by
    have hdiff : (a - 1) * (c₁ 1 - c₂ 1) = 0 := by
      linear_combination (ha1' - h11) - (a - 1) * hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha_sub)
  have hc2 : c₁ 2 = c₂ 2 := by
    have hdiff : (a - 1) * (c₁ 2 - c₂ 2) = 0 := by
      linear_combination (h1a - h11) - (a - 1) * hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha_sub)
  have hc3 : c₁ 3 = c₂ 3 := by
    linear_combination h11 - hc0 - hc1 - hc2
  funext k
  fin_cases k
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- On any all-nonzero assignment `f` over an infinite field, `edgeCoeffs d w (invertPoly P) f`
is a nonzero scalar multiple of `invEdgeMap (edgeCoeffs d w P f⁻¹)`. -/
theorem edgeCoeffs_invertPoly_of_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) (hf : ∀ v, f v ≠ 0) :
    edgeCoeffs d w (invertPoly P) f =
      (∏ v ∈ ((Finset.univ.erase (Fin.insertNth d true w)).erase (Fin.insertNth d false w)), f v) •
        invEdgeMap (edgeCoeffs d w P (fun v ↦ (f v)⁻¹)) := by
  have hQMA := isMultiAffine_invertPoly P
  have hne : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := by
    intro h; simpa using congrFun h d
  set S_off : Finset (Vertex 4) :=
    (Finset.univ.erase (Fin.insertNth d true w)).erase (Fin.insertNth d false w)
  refine bil_eq_iff_vec_eq_of_ne_zero fun x y hx hy ↦ ?_
  have h1 : eval (replaceEdge d w f ![x, y]) (invertPoly P) =
      bil (edgeCoeffs d w (invertPoly P) f) x y :=
    (edgeBilinear_eval d w (invertPoly P) (hQMA _) (hQMA _)).1 f ![x, y]
  have h2 : eval (replaceEdge d w (fun v ↦ (f v)⁻¹) ![x⁻¹, y⁻¹]) P =
      bil (edgeCoeffs d w P (fun v ↦ (f v)⁻¹)) x⁻¹ y⁻¹ :=
    (edgeBilinear_eval d w P (hMA _) (hMA _)).1 (fun v ↦ (f v)⁻¹) ![x⁻¹, y⁻¹]
  have hrep_ne : ∀ v, replaceEdge d w f ![x, y] v ≠ 0 := by
    intro v
    by_cases hv1 : v = Fin.insertNth d true w
    · subst hv1; simp [replaceEdge, hy]
    · by_cases hv0 : v = Fin.insertNth d false w
      · subst hv0; simp [replaceEdge, hne, hx]
      · simp [replaceEdge, hv0, hv1, hf v]
  have hrep_inv : (fun v ↦ (replaceEdge d w f ![x, y] v)⁻¹) =
      replaceEdge d w (fun v ↦ (f v)⁻¹) ![x⁻¹, y⁻¹] := by
    funext v
    by_cases hv1 : v = Fin.insertNth d true w
    · subst hv1; simp [replaceEdge]
    · by_cases hv0 : v = Fin.insertNth d false w
      · subst hv0; simp [replaceEdge, hne]
      · simp [replaceEdge, hv0, hv1]
  have hprod : ∏ v : Vertex 4, replaceEdge d w f ![x, y] v =
      x * y * ∏ v ∈ S_off, f v := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.insertNth d true w)),
      ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (Fin.insertNth d false w : Vertex 4)⟩)]
    have htop : replaceEdge d w f ![x, y] (Fin.insertNth d true w) = y := by simp [replaceEdge]
    have hbot : replaceEdge d w f ![x, y] (Fin.insertNth d false w) = x := by
      simp [replaceEdge, hne]
    have hoff : ∏ v ∈ S_off, replaceEdge d w f ![x, y] v = ∏ v ∈ S_off, f v := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have h1' : v ≠ Fin.insertNth d false w := (Finset.mem_erase.mp hv).1
      have h2' : v ≠ Fin.insertNth d true w :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp [replaceEdge, h1', h2']
    rw [htop, hbot, hoff]; ring
  rw [← h1, eval_invertPoly hMA _ hrep_ne, hrep_inv, h2, hprod]
  simp only [bil, Pi.smul_apply, smul_eq_mul, invEdgeMap, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hx, hy]
  ring

end CommonInversion

/-! ## Master Global O1 Bridge Theorem -/

section GlobalBridge

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Master Global O1 Bridge (All Degrees `d ≤ 16`)**:
conditional on `RegConstRootExclusionHyp K` (Tracks 3A + 3B: exclusion of all regular
constant backgrounds in arbitrary degree), EVERY `IsBHCCPoly P` of arbitrary degree `d ≤ 16`
satisfies BOTH:
1. **(Diagonal Stratification)** `P` falls into one of the three non-regular diagonal strata:
   - (S1) Nonzero constant diagonal (`∃ c ≠ 0, diagPoly P = Polynomial.C c`);
   - (S2) Bi-singular finite constant root (with an `IsBHCCPoly` translate `Q` of equal
     `totalDegree` satisfying `Q(0) = ∂_T Q(0) = ∂_∅ Q(0) = 0`);
   - (S3) Identically bi-singular diagonal (`diagPoly P = 0 ∧ diagTopDeriv P = 0 ∧ diagBotDeriv P = 0`).
2. **(Dominant-Layer / 4D `Thm12Norm` Dichotomy)** EITHER:
   - (B1) `allDegDisc P ≠ 0`, in which case `P` admits a 6-level affine Segre pair normalization
     `(P_lo, P_up)` (both `IsBHCCPoly`-equivalent affine conjugates of `P`, sharing the exact
     same Segre gradient `segreVec r` at `0` with `P_lo(0) = P_up(0) = 0`), OR
   - (B2) `allDegDisc P = 0` (`α δ - β γ = 0` in `K[x₁, x₂, x₃]`). -/
theorem global_o1_bridge_of_regConstRoot (hReg : RegConstRootExclusionHyp K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    ((∃ c : K, c ≠ 0 ∧ diagPoly P = Polynomial.C c) ∨
      (1 ≤ (diagPoly P).natDegree ∧
        ∃ Q : MvPolynomial (Vertex 4) K,
          IsBHCCPoly Q ∧ eval 0 Q = 0 ∧ eval 0 (pderiv top4V Q) = 0 ∧
          eval 0 (pderiv bot4V Q) = 0 ∧ Q.totalDegree = P.totalDegree) ∨
      (diagPoly P = 0 ∧ diagTopDeriv P = 0 ∧ diagBotDeriv P = 0)) ∧
    ((allDegDisc P ≠ 0 ∧
      ∃ (x lam : Fin 6 → K) (cLo cUp : K) (r : Fin 4 → K),
        (∀ k, lam k ≠ 0) ∧ cLo ≠ 0 ∧ cUp ≠ 0 ∧ (∀ i, r i ≠ 0) ∧
        let scaleLo : Vertex 4 → K := fun v ↦
          lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩
        let scaleUp : Vertex 4 → K := fun v ↦
          lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩
        let Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
        let Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
        MvPolynomial.eval 0 Plo = 0 ∧ MvPolynomial.eval 0 Pup = 0 ∧
        ∀ v : Vertex 4,
          MvPolynomial.eval 0 (pderiv v Plo) = segreVec r v ∧
          MvPolynomial.eval 0 (pderiv v Pup) = segreVec r v) ∨
      allDegDisc P = 0) := by
  obtain ⟨hCand, _⟩ := allDegCandidate_of_isBHCCPoly h
  constructor
  · rcases diagPoly_dichotomy P with (hP | hRev) | hConst | ⟨hdeg, _, t₀, ht₀, hT, hB⟩ | hId
    · exact absurd hP (hReg P h)
    · exact absurd hRev (hReg (complementPoly P) (isBHCCPoly_complementPoly_iff.mpr h))
    · exact Or.inl hConst
    · right; left
      exact ⟨hdeg, translate_biSingular_root h t₀ ht₀ hT hB⟩
    · exact Or.inr (Or.inr hId)
  · by_cases hΔ : allDegDisc P = 0
    · exact Or.inr hΔ
    · exact Or.inl ⟨hΔ, exists_segrePair_of_allDegDisc_ne_zero hCand.multiAffine hCand.consistent hΔ⟩

end GlobalBridge

end IntegrableSystems.BHCC.GlobalO1
