module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDefs

/-!
# 6-Level Coordinate-Wise Möbius Gauge Transformation (`PairMobiusGauge`)

Defines the general coordinate-wise multiaffine Möbius transform `mobiusLevel a P`
(expanding `∏_v (1 + a_v X_v) * P(X_v / (1 + a_v X_v))`) and its 6-level 5-cube specialization
`(levelLo c, levelUp c)` for `c : Fin 6 → K`, proving:

1. Exact multiaffinity (`degreeOf_mobiusLevel_le_one`), coefficient formula
   (`coeff_mobiusLevel_sqExp`), additive group law (`mobiusLevel_comp`), and invertibility
   (`mobiusLevel_neg_cancel`).
2. Preservation of `eval 0`, `∇(0)`, and exact degree-2 gauge shift formula
   `coeff_mobiusLevel_pair`:
     `(mobiusLevel a P).coeff {u, v} = P.coeff {u, v} + a v * g u + a u * g v`.
3. Power-series evaluation identity (`eval₂_mobiusLevel`) and preservation of
   `PairHasFormalCompletion` under ANY 6-level gauge `c : Fin 6 → K`
   (`pairHasFormalCompletion_mobiusLevel6`).
4. Preservation of `EdgeSectionMinorsZero` under arbitrary coordinate-wise `mobiusLevel a`
   (`edgeSectionMinorsZero_mobiusLevel`), yielding the immediate `E1Edge` exclusion criterion
   `not_e1Edge_of_mobiusLevel_edgeSectionMinorsZero` (which rules out BOTH the open-torus linear
   normal form AND the mixed-sign-corner `QSign` normal forms!).

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial Function BilinearRank
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section GeneralMobiusLevel

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Coordinate-wise multiaffine Möbius transformation expanding
`∏_v (1 + a_v X_v) * P(X_v / (1 + a_v X_v))`. -/
noncomputable def mobiusLevel (a : σ → R) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ S : Finset σ,
    C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (∏ v ∈ Sᶜ, (1 + C (a v) * X v))

theorem mobiusLevel_zero {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    mobiusLevel (0 : σ → R) P = P := by
  simp only [mobiusLevel, Pi.zero_apply, map_zero, zero_mul, add_zero, Finset.prod_const_one, mul_one]
  exact (eq_sum_sqExp_of_multiaffine hP).symm

theorem degreeOf_mobiusLevel_le_one (a : σ → R) (P : MvPolynomial σ R) (v : σ) :
    (mobiusLevel a P).degreeOf v ≤ 1 := by
  classical
  have hexp : ∀ S : Finset σ,
      C (P.coeff (sqExp S)) * (∏ u ∈ S, X u) * (∏ u ∈ Sᶜ, (1 + C (a u) * X u)) =
        ∑ T ∈ Sᶜ.powerset, C (P.coeff (sqExp S) * ∏ u ∈ T, a u) * ∏ u ∈ S ∪ T, X u := by
    intro S
    have hcomm : ∏ u ∈ Sᶜ, ((1 : MvPolynomial σ R) + C (a u) * X u) =
        ∏ u ∈ Sᶜ, (C (a u) * X u + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, map_mul,
      Finset.prod_union hdisj]
    ring
  unfold mobiusLevel
  rw [Finset.sum_congr rfl fun S _ ↦ hexp S]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one (S ∪ T) v)

theorem coeff_mobiusLevel_sqExp (a : σ → R) (P : MvPolynomial σ R) (U : Finset σ) :
    (mobiusLevel a P).coeff (sqExp U) =
      ∑ S ∈ U.powerset, P.coeff (sqExp S) * ∏ v ∈ U \ S, a v := by
  classical
  unfold mobiusLevel
  rw [coeff_sum]
  have hterm (S : Finset σ) :
      (C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (∏ v ∈ Sᶜ, (1 + C (a v) * X v))).coeff (sqExp U) =
        if S ⊆ U then P.coeff (sqExp S) * ∏ v ∈ U \ S, a v else 0 := by
    have hexp : ∏ v ∈ Sᶜ, ((1 : MvPolynomial σ R) + C (a v) * X v) =
        ∑ T ∈ Sᶜ.powerset, C (∏ v ∈ T, a v) * ∏ v ∈ T, X v := by
      have hcomm : ∏ v ∈ Sᶜ, ((1 : MvPolynomial σ R) + C (a v) * X v) =
          ∏ v ∈ Sᶜ, (C (a v) * X v + 1) :=
        Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod]
    rw [hexp, Finset.mul_sum, coeff_sum]
    have hsub (T : Finset σ) (hT : T ∈ Sᶜ.powerset) :
        (C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (C (∏ v ∈ T, a v) * ∏ v ∈ T, X v)).coeff
          (sqExp U) =
        if S ∪ T = U then P.coeff (sqExp S) * ∏ v ∈ T, a v else 0 := by
      have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
      have hrew : C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (C (∏ v ∈ T, a v) * ∏ v ∈ T, X v) =
          C (P.coeff (sqExp S) * ∏ v ∈ T, a v) * ∏ v ∈ S ∪ T, X v := by
        rw [Finset.prod_union hdisj, map_mul]; ring
      rw [hrew, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      by_cases h : S ∪ T = U
      · simp [h]
      · have hne : sqExp (S ∪ T) ≠ sqExp U := fun heq ↦ h (sqExp_injective heq)
        simp [h, hne]
    rw [Finset.sum_congr rfl hsub]
    by_cases hSU : S ⊆ U
    · rw [ite_eq_left hSU, Finset.sum_eq_single (U \ S)]
      · rw [ite_eq_left (Finset.union_sdiff_of_subset hSU)]
      · intro T hT hne
        have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
        have : S ∪ T ≠ U := fun hu ↦ hne (by rw [← hu, Finset.union_sdiff_cancel_left hdisj])
        simp [this]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_powerset]
        intro v hv; simp [(Finset.mem_sdiff.mp hv).2]
    · rw [ite_eq_right hSU]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have : S ∪ T ≠ U := fun hu ↦ hSU (hu ▸ Finset.subset_union_left)
      simp [this]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp

theorem coeff_mobiusLevel_comp_sqExp (a b : σ → R) (P : MvPolynomial σ R) (U : Finset σ) :
    (mobiusLevel a (mobiusLevel b P)).coeff (sqExp U) =
      (mobiusLevel (a + b) P).coeff (sqExp U) := by
  rw [coeff_mobiusLevel_sqExp, coeff_mobiusLevel_sqExp]
  have hstep : ∑ T ∈ U.powerset, (mobiusLevel b P).coeff (sqExp T) * ∏ v ∈ U \ T, a v =
      ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
        if S ⊆ T then P.coeff (sqExp S) * (∏ v ∈ T \ S, b v) * (∏ v ∈ U \ T, a v) else 0 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [coeff_mobiusLevel_sqExp, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h ↦ h.2⟩
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp hS
  rw [← Finset.sum_filter]
  have hfilt : U.powerset.filter (fun T ↦ S ⊆ T) = (U \ S).powerset.image (S ∪ ·) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hTU, hST⟩
      exact ⟨T \ S, Finset.sdiff_subset_sdiff hTU le_rfl, Finset.union_sdiff_of_subset hST⟩
    · rintro ⟨W, hW, rfl⟩
      exact ⟨Finset.union_subset hSU (hW.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [hfilt, Finset.sum_image]
  · have hprod : ∏ v ∈ U \ S, (a + b) v =
        ∑ W ∈ (U \ S).powerset, (∏ v ∈ W, b v) * ∏ v ∈ (U \ S) \ W, a v := by
      have hcomm : ∏ v ∈ U \ S, (a + b) v = ∏ v ∈ U \ S, (b v + a v) :=
        Finset.prod_congr rfl fun v _ ↦ add_comm (a v) (b v)
      rw [hcomm, Finset.prod_add]
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hWS : Disjoint S W := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW)
    have h1 : (S ∪ W) \ S = W := Finset.union_sdiff_cancel_left hWS
    have h2 : U \ (S ∪ W) = (U \ S) \ W := by
      ext v; simp; tauto
    rw [h1, h2]; ring
  · intro W₁ hW₁ W₂ hW₂ heq
    have hd₁ : Disjoint S W₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW₁)
    have hd₂ : Disjoint S W₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW₂)
    have hdiff := congrArg (· \ S) heq
    rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hdiff

theorem mobiusLevel_comp (a b : σ → R) (P : MvPolynomial σ R) :
    mobiusLevel a (mobiusLevel b P) = mobiusLevel (a + b) P := by
  have h1 := degreeOf_mobiusLevel_le_one a (mobiusLevel b P)
  have h2 := degreeOf_mobiusLevel_le_one (a + b) P
  rw [eq_sum_sqExp_of_multiaffine h1, eq_sum_sqExp_of_multiaffine h2]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [coeff_mobiusLevel_comp_sqExp]

theorem mobiusLevel_neg_cancel (a : σ → R) {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    mobiusLevel (-a) (mobiusLevel a P) = P := by
  rw [mobiusLevel_comp, neg_add_cancel, mobiusLevel_zero hP]

/-- Evaluation identity for `mobiusLevel` in any commutative ring where `1 + φ (a v) * f v` are
explicitly inverted by `inv v`. -/
theorem eval₂_mobiusLevel {S : Type*} [CommRing S] (φ : R →+* S) (a : σ → R)
    {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1)
    (f inv : σ → S) (hinv : ∀ v, (1 + φ (a v) * f v) * inv v = 1) :
    eval₂ φ f (mobiusLevel a P) =
      (∏ v, (1 + φ (a v) * f v)) * eval₂ φ (fun v ↦ f v * inv v) P := by
  classical
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hP]
  simp only [mobiusLevel, eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X,
    eval₂_add, eval₂_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hsplit : (∏ v : σ, (1 + φ (a v) * f v)) =
      (∏ v ∈ T, (1 + φ (a v) * f v)) * (∏ v ∈ Tᶜ, (1 + φ (a v) * f v)) :=
    (Finset.prod_mul_prod_compl T _).symm
  have hcancel : (∏ v ∈ T, (1 + φ (a v) * f v)) * (∏ v ∈ T, (f v * inv v)) = ∏ v ∈ T, f v := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    calc (1 + φ (a v) * f v) * (f v * inv v)
        = f v * ((1 + φ (a v) * f v) * inv v) := by ring
      _ = f v * 1 := by rw [hinv v]
      _ = f v := mul_one _
  calc φ (P.coeff (sqExp T)) * (∏ v ∈ T, f v) * ∏ v ∈ Tᶜ, (1 + φ (a v) * f v)
      = (∏ v ∈ T, (1 + φ (a v) * f v)) * (∏ v ∈ Tᶜ, (1 + φ (a v) * f v)) *
          (φ (P.coeff (sqExp T)) * ∏ v ∈ T, (f v * inv v)) := by
        rw [← hcancel]; ring
    _ = (∏ v : σ, (1 + φ (a v) * f v)) * (φ (P.coeff (sqExp T)) * ∏ v ∈ T, (f v * inv v)) := by
        rw [hsplit]

theorem eval_mobiusLevel {K : Type*} [Field K] (a : σ → K)
    {P : MvPolynomial σ K} (hP : ∀ v, P.degreeOf v ≤ 1)
    (f : σ → K) (hf : ∀ v, 1 + a v * f v ≠ 0) :
    eval f (mobiusLevel a P) =
      (∏ v, (1 + a v * f v)) * eval (fun v ↦ f v / (1 + a v * f v)) P := by
  have h := eval₂_mobiusLevel (RingHom.id K) a hP f (fun v ↦ (1 + a v * f v)⁻¹)
    (fun v ↦ mul_inv_cancel₀ (hf v))
  simpa only [eval₂_id, RingHom.id_apply, ← div_eq_mul_inv] using h

theorem eval_zero_mobiusLevel (a : σ → R) {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    eval 0 (mobiusLevel a P) = eval 0 P := by
  have h := eval₂_mobiusLevel (RingHom.id R) a hP 0 (fun _ ↦ 1) (fun v ↦ by simp)
  simpa [eval₂_id] using h

theorem eval_zero_pderiv_mobiusLevel (a : σ → R) {P : MvPolynomial σ R}
    (h0 : eval 0 P = 0) (v : σ) :
    eval 0 (pderiv v (mobiusLevel a P)) = eval 0 (pderiv v P) := by
  have hcoeff : ∀ Q : MvPolynomial σ R, eval 0 (pderiv v Q) = Q.coeff (sqExp {v}) := by
    intro Q
    rw [eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]
    simp [sqExp]
  rw [hcoeff, hcoeff, coeff_mobiusLevel_sqExp]
  have hpow : ({v} : Finset σ).powerset = {∅, {v}} := by
    ext S; simp [Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (by simp)]
  have hc0 : P.coeff (sqExp (∅ : Finset σ)) = 0 := by
    simpa [sqExp, eval_zero, constantCoeff_eq] using h0
  simp [hc0]

/-- Exact quadratic shift formula under `mobiusLevel a` when `P(0) = 0`:
for distinct `u ≠ v`,
`(mobiusLevel a P).coeff {u, v} = P.coeff {u, v} + a v * P.coeff {u} + a u * P.coeff {v}`. -/
theorem coeff_mobiusLevel_pair (a : σ → R) {P : MvPolynomial σ R} (h0 : eval 0 P = 0)
    {u v : σ} (huv : u ≠ v) :
    (mobiusLevel a P).coeff (sqExp ({u, v} : Finset σ)) =
      P.coeff (sqExp {u, v}) + a v * P.coeff (sqExp {u}) + a u * P.coeff (sqExp {v}) := by
  rw [coeff_mobiusLevel_sqExp]
  have hpow : ({u, v} : Finset σ).powerset = {∅, {u}, {v}, {u, v}} := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hS
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ by simpa using hS hx, fun hx ↦ hx.elim (· ▸ hu) (· ▸ hv)⟩
      · right; left; ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by
          have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_right (fun h ↦ hv (h ▸ hx)), fun hx ↦ hx ▸ hu⟩
      · right; right; left; ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by
          have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left (fun h ↦ hu (h ▸ hx)), fun hx ↦ hx ▸ hv⟩
      · left; ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
  have hne01 : (∅ : Finset σ) ≠ {u} := by simp
  have hne02 : (∅ : Finset σ) ≠ {v} := by simp
  have hne03 : (∅ : Finset σ) ≠ {u, v} := (Finset.insert_nonempty u {v}).ne_empty.symm
  have hne12 : ({u} : Finset σ) ≠ {v} := by intro h; exact huv (Finset.singleton_injective h)
  have hne13 : ({u} : Finset σ) ≠ {u, v} := by
    intro h; have := congrArg (v ∈ ·) h; simp [huv.symm] at this
  have hne23 : ({v} : Finset σ) ≠ {u, v} := by
    intro h; have := congrArg (u ∈ ·) h; simp [huv] at this
  rw [hpow, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_pair hne23]
  have hc0 : P.coeff (sqExp (∅ : Finset σ)) = 0 := by
    simpa [sqExp, eval_zero, constantCoeff_eq] using h0
  have hd1 : ({u, v} : Finset σ) \ {u} = {v} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, hx ▸ huv.symm⟩⟩
  have hd2 : ({u, v} : Finset σ) \ {v} = {u} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, hx ▸ huv⟩⟩
  rw [hc0, zero_mul, zero_add, hd1, hd2, Finset.sdiff_self]
  simp; ring

end GeneralMobiusLevel

section SixLevelGauge

variable {K : Type*} [Field K]

/-- Lower-face 6-level Möbius parameter vector `a_lo(v) = c_{|v|}`. -/
def levelLo (c : Fin 6 → K) : Vertex 4 → K :=
  fun v ↦ c ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩

/-- Upper-face 6-level Möbius parameter vector `a_up(v) = c_{|v|+1}`. -/
def levelUp (c : Fin 6 → K) : Vertex 4 → K :=
  fun v ↦ c ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩

/-- **6-level Möbius gauge invariance of `PairHasFormalCompletion`**:
for ANY 6 scalars `c : Fin 6 → K`, applying `mobiusLevel (levelLo c)` to `Plo` and
`mobiusLevel (levelUp c)` to `Pup` preserves `PairHasFormalCompletion`! -/
theorem pairHasFormalCompletion_mobiusLevel6 (c : Fin 6 → K)
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hLoMA : IsMultiAffine Plo) (hUpMA : IsMultiAffine Pup)
    (hComp : PairHasFormalCompletion Plo Pup) :
    PairHasFormalCompletion (mobiusLevel (levelLo c) Plo) (mobiusLevel (levelUp c) Pup) := by
  intro a ha
  let cw (w : Vertex 5) : K :=
    c ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩
  -- For each `v : InitialVertex 4`, `1 + C (cw v) * a v` has constant term `1`, hence is a unit in `PowerSeries K`!
  have hunit_a : ∀ v : InitialVertex 4, IsUnit (1 + PowerSeries.C (cw v.val) * a v) := fun v ↦
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [ha v])
  let a' : InitialData 4 (PowerSeries K) := fun v ↦
    a v * (hunit_a v).unit⁻¹.val
  have ha' : ∀ v : InitialVertex 4, PowerSeries.constantCoeff (a' v) = 0 := fun v ↦ by
    simp [a', ha v]
  obtain ⟨z, hz_init, hz_const, hz_lo, hz_up⟩ := hComp a' ha'
  -- Invert `y = z / (1 - C (cw w) * z)` so `z = y / (1 + C (cw w) * y)`!
  have hunit_z : ∀ w : Vertex 5, IsUnit (1 - PowerSeries.C (cw w) * z w) := fun w ↦
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hz_const w])
  let y : Vertex 5 → PowerSeries K := fun w ↦ z w * (hunit_z w).unit⁻¹.val
  have hy_const : ∀ w : Vertex 5, PowerSeries.constantCoeff (y w) = 0 := fun w ↦ by
    simp [y, hz_const w]
  have hy_denom : ∀ w : Vertex 5,
      (1 + PowerSeries.C (cw w) * y w) * (1 - PowerSeries.C (cw w) * z w) = 1 := by
    intro w
    have hmul : (1 - PowerSeries.C (cw w) * z w) * (hunit_z w).unit⁻¹.val = 1 :=
      (hunit_z w).mul_val_inv
    dsimp only [y]
    calc (1 + PowerSeries.C (cw w) * (z w * (hunit_z w).unit⁻¹.val)) * (1 - PowerSeries.C (cw w) * z w)
        = (1 - PowerSeries.C (cw w) * z w) +
            PowerSeries.C (cw w) * z w * ((1 - PowerSeries.C (cw w) * z w) * (hunit_z w).unit⁻¹.val) := by ring
      _ = (1 - PowerSeries.C (cw w) * z w) + PowerSeries.C (cw w) * z w * 1 := by rw [hmul]
      _ = 1 := by ring
  have hy_rel : ∀ w : Vertex 5, y w * (1 - PowerSeries.C (cw w) * z w) = z w := by
    intro w
    dsimp only [y]
    have hmul : (hunit_z w).unit⁻¹.val * (1 - PowerSeries.C (cw w) * z w) = 1 :=
      (hunit_z w).val_inv_mul
    rw [mul_assoc, hmul, mul_one]
  refine ⟨y, ?_, hy_const, ?_, ?_⟩
  · intro v
    have h1 : (1 - PowerSeries.C (cw v.val) * a' v) * (1 + PowerSeries.C (cw v.val) * a v) = 1 := by
      have hmul : (hunit_a v).unit⁻¹.val * (1 + PowerSeries.C (cw v.val) * a v) = 1 :=
        (hunit_a v).val_inv_mul
      dsimp only [a']
      calc (1 - PowerSeries.C (cw v.val) * (a v * (hunit_a v).unit⁻¹.val)) *
              (1 + PowerSeries.C (cw v.val) * a v)
          = (1 + PowerSeries.C (cw v.val) * a v) -
              PowerSeries.C (cw v.val) * a v *
                ((hunit_a v).unit⁻¹.val * (1 + PowerSeries.C (cw v.val) * a v)) := by ring
        _ = (1 + PowerSeries.C (cw v.val) * a v) - PowerSeries.C (cw v.val) * a v * 1 := by rw [hmul]
        _ = 1 := by ring
    have hmul_eq : y v.val * (1 - PowerSeries.C (cw v.val) * z v.val) =
        a v * (1 - PowerSeries.C (cw v.val) * z v.val) := by
      rw [hy_rel v.val, hz_init v]
      have hmul : (hunit_a v).unit⁻¹.val * (1 + PowerSeries.C (cw v.val) * a v) = 1 :=
        (hunit_a v).val_inv_mul
      -- Multiply both sides by `1 + C (cw v) * a v` (which is a unit)
      apply (hunit_a v).mul_right_cancel
      dsimp only [a']
      calc a v * (hunit_a v).unit⁻¹.val * (1 + PowerSeries.C (cw v.val) * a v)
          = a v * ((hunit_a v).unit⁻¹.val * (1 + PowerSeries.C (cw v.val) * a v)) := by ring
        _ = a v * 1 := by rw [hmul]
        _ = a v * ((1 - PowerSeries.C (cw v.val) * a' v) * (1 + PowerSeries.C (cw v.val) * a v)) := by
            rw [h1]
        _ = a v * (1 - PowerSeries.C (cw v.val) * (a v * (hunit_a v).unit⁻¹.val)) *
              (1 + PowerSeries.C (cw v.val) * a v) := by dsimp only [a']; ring
    exact (hunit_z v.val).mul_right_cancel hmul_eq
  · intro i
    have hcw_lo : ∀ v : Vertex 4, levelLo c v = cw (Fin.insertNth i false v) := fun v ↦ by
      dsimp only [levelLo, cw]; congr 1; apply Fin.ext
      simp [Cube.CountingCompletion.weight_insertNth]
    rw [eval₂_mobiusLevel PowerSeries.C (levelLo c) hLoMA
      (fun v ↦ y (Fin.insertNth i false v))
      (fun v ↦ 1 - PowerSeries.C (cw (Fin.insertNth i false v)) * z (Fin.insertNth i false v))
      (fun v ↦ by rw [hcw_lo v]; exact hy_denom _)]
    have harg : (fun v : Vertex 4 ↦ y (Fin.insertNth i false v) *
        (1 - PowerSeries.C (cw (Fin.insertNth i false v)) * z (Fin.insertNth i false v))) =
        fun v ↦ z (Fin.insertNth i false v) := funext fun v ↦ hy_rel _
    rw [harg, hz_lo i, mul_zero]
  · intro i
    have hcw_up : ∀ v : Vertex 4, levelUp c v = cw (Fin.insertNth i true v) := fun v ↦ by
      dsimp only [levelUp, cw]; congr 1; apply Fin.ext
      simp [Cube.CountingCompletion.weight_insertNth, add_comm]
    rw [eval₂_mobiusLevel PowerSeries.C (levelUp c) hUpMA
      (fun v ↦ y (Fin.insertNth i true v))
      (fun v ↦ 1 - PowerSeries.C (cw (Fin.insertNth i true v)) * z (Fin.insertNth i true v))
      (fun v ↦ by rw [hcw_up v]; exact hy_denom _)]
    have harg : (fun v : Vertex 4 ↦ y (Fin.insertNth i true v) *
        (1 - PowerSeries.C (cw (Fin.insertNth i true v)) * z (Fin.insertNth i true v))) =
        fun v ↦ z (Fin.insertNth i true v) := funext fun v ↦ hy_rel _
    rw [harg, hz_up i, mul_zero]

/-! ## Preservation of `EdgeSectionMinorsZero` under `mobiusLevel a` -/

/-- Linear action on bilinear edge coefficients induced by `(x, y) ↦ (x/(1+a₀ x), y/(1+a₁ y))`. -/
def mobiusEdgeMap (a₀ a₁ : K) (c : Fin 4 → K) : Fin 4 → K :=
  ![c 0 + a₁ * c 1 + a₀ * c 2 + a₀ * a₁ * c 3,
    c 1 + a₀ * c 3,
    c 2 + a₁ * c 3,
    c 3]

theorem bil_mobiusEdgeMap (a₀ a₁ : K) (c : Fin 4 → K) (x y : K)
    (hx : 1 + a₀ * x ≠ 0) (hy : 1 + a₁ * y ≠ 0) :
    bil (mobiusEdgeMap a₀ a₁ c) x y =
      (1 + a₀ * x) * (1 + a₁ * y) * bil c (x / (1 + a₀ * x)) (y / (1 + a₁ * y)) := by
  simp only [bil, mobiusEdgeMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hx, hy]
  ring

theorem mobiusEdgeMap_add (a₀ a₁ : K) (u v : Fin 4 → K) :
    mobiusEdgeMap a₀ a₁ (u + v) = mobiusEdgeMap a₀ a₁ u + mobiusEdgeMap a₀ a₁ v := by
  funext k; fin_cases k <;> simp [mobiusEdgeMap] <;> ring

theorem mobiusEdgeMap_smul (a₀ a₁ α : K) (u : Fin 4 → K) :
    mobiusEdgeMap a₀ a₁ (α • u) = α • mobiusEdgeMap a₀ a₁ u := by
  funext k; fin_cases k <;> simp [mobiusEdgeMap] <;> ring

/-- On any off-edge evaluation point `f` with `∀ u ∉ {v₀, v₁}, 1 + a u * f u ≠ 0`,
`edgeCoeffs d w (mobiusLevel a P) f` is a scalar multiple of `mobiusEdgeMap a₀ a₁ (edgeCoeffs d w P f')`! -/
theorem edgeCoeffs_mobiusLevel [Infinite K] (a : Vertex 4 → K)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K)
    (hf : ∀ u : Vertex 4, u ≠ Fin.insertNth d false w → u ≠ Fin.insertNth d true w →
      1 + a u * f u ≠ 0) :
    let v0 := Fin.insertNth d false w
    let v1 := Fin.insertNth d true w
    let prodOff : K := ∏ u ∈ (Finset.univ.erase v0).erase v1, (1 + a u * f u)
    edgeCoeffs d w (mobiusLevel a P) f =
      prodOff • mobiusEdgeMap (a v0) (a v1)
        (edgeCoeffs d w P (fun u ↦ f u / (1 + a u * f u))) := by
  intro v0 v1 prodOff
  have hQMA := degreeOf_mobiusLevel_le_one a P
  have hne : v0 ≠ v1 := by intro h; simpa [v0, v1] using congrFun h d
  -- Both sides are bilinear polynomials in `(x, y)` agreeing on the infinite set `{x : 1+a₀ x ≠ 0} × {y : 1+a₁ y ≠ 0}`!
  have hbil_open : ∀ x y : K, 1 + a v0 * x ≠ 0 → 1 + a v1 * y ≠ 0 →
      bil (edgeCoeffs d w (mobiusLevel a P) f) x y =
        bil (prodOff • mobiusEdgeMap (a v0) (a v1)
          (edgeCoeffs d w P (fun u ↦ f u / (1 + a u * f u)))) x y := by
    intro x y hx hy
    have h1 : eval (replaceEdge d w f ![x, y]) (mobiusLevel a P) =
        bil (edgeCoeffs d w (mobiusLevel a P) f) x y :=
      (edgeBilinear_eval d w (mobiusLevel a P) (hQMA _) (hQMA _)).1 f ![x, y]
    have h2 : eval (replaceEdge d w (fun u ↦ f u / (1 + a u * f u))
          ![x / (1 + a v0 * x), y / (1 + a v1 * y)]) P =
        bil (edgeCoeffs d w P (fun u ↦ f u / (1 + a u * f u)))
          (x / (1 + a v0 * x)) (y / (1 + a v1 * y)) :=
      (edgeBilinear_eval d w P (hMA _) (hMA _)).1 (fun u ↦ f u / (1 + a u * f u))
        ![x / (1 + a v0 * x), y / (1 + a v1 * y)]
    have hnz : ∀ u : Vertex 4, 1 + a u * replaceEdge d w f ![x, y] u ≠ 0 := by
      intro u
      by_cases hu1 : u = v1
      · subst hu1; simpa [replaceEdge, v1] using hy
      · by_cases hu0 : u = v0
        · subst hu0; simpa [replaceEdge, v0, v1, hne] using hx
        · simpa [replaceEdge, v0, v1, hu0, hu1] using hf u hu0 hu1
    have hprod_split : (∏ u : Vertex 4, (1 + a u * replaceEdge d w f ![x, y] u)) =
        prodOff * ((1 + a v0 * x) * (1 + a v1 * y)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v1),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v0⟩)]
      have hrest : ∏ u ∈ (Finset.univ.erase v1).erase v0, (1 + a u * replaceEdge d w f ![x, y] u) =
          prodOff := by
        rw [Finset.erase_right_comm]
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have hu1 : u ≠ v1 := (Finset.mem_erase.mp hu).1
        have hu0 : u ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp [replaceEdge, v0, v1, hu0, hu1]
      rw [hrest]
      simp only [replaceEdge, v0, v1, update_self, update_of_ne hne,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have harg_eq : (fun u ↦ replaceEdge d w f ![x, y] u / (1 + a u * replaceEdge d w f ![x, y] u)) =
        replaceEdge d w (fun u ↦ f u / (1 + a u * f u)) ![x / (1 + a v0 * x), y / (1 + a v1 * y)] := by
      funext u
      by_cases hu1 : u = v1
      · subst hu1; simp [replaceEdge, v1]
      · by_cases hu0 : u = v0
        · subst hu0; simp [replaceEdge, v0, v1, hne]
        · simp [replaceEdge, v0, v1, hu0, hu1]
    rw [← h1, eval_mobiusLevel a hMA _ hnz, hprod_split, harg_eq, h2]
    have hbil_smul : ∀ (s : K) (c : Fin 4 → K), bil (s • c) x y = s * bil c x y := fun s c ↦ by
      simp [bil]; ring
    rw [hbil_smul, bil_mobiusEdgeMap (a v0) (a v1) _ x y hx hy]
    ring
  -- Extend from `{x : 1 + a₀ x ≠ 0} × {y : 1 + a₁ y ≠ 0}` to all `(x, y)` (bilinear polynomials over infinite `K`)!
  classical
  apply bil_eq_iff_vec_eq
  let c1 := edgeCoeffs d w (mobiusLevel a P) f
  let c2 := prodOff • mobiusEdgeMap (a v0) (a v1) (edgeCoeffs d w P (fun u ↦ f u / (1 + a u * f u)))
  have hex_x : ∃ x₁ x₂ : K, x₁ ≠ x₂ ∧ 1 + a v0 * x₁ ≠ 0 ∧ 1 + a v0 * x₂ ≠ 0 := by
    have hbad : ∃ S : Finset K, ∀ x : K, x ∉ S → 1 + a v0 * x ≠ 0 := by
      by_cases ha0 : a v0 = 0
      · exact ⟨∅, fun x _ ↦ by simp [ha0]⟩
      · refine ⟨{-(a v0)⁻¹}, fun x hx h0 ↦ hx (Finset.mem_singleton.mpr ?_)⟩
        have : a v0 * x = -1 := eq_neg_of_add_eq_zero_right h0
        calc x = (a v0)⁻¹ * (a v0 * x) := by field_simp [ha0]
          _ = -(a v0)⁻¹ := by rw [this]; ring
    obtain ⟨S, hS⟩ := hbad
    obtain ⟨x₁, hx₁⟩ := Infinite.exists_notMem_finset S
    obtain ⟨x₂, hx₂⟩ := Infinite.exists_notMem_finset (insert x₁ S)
    exact ⟨x₁, x₂, fun h ↦ hx₂ (Finset.mem_insert.mpr (Or.inl h.symm)),
      hS x₁ hx₁, hS x₂ fun h ↦ hx₂ (Finset.mem_insert_of_mem h)⟩
  have hex_y : ∃ y₁ y₂ : K, y₁ ≠ y₂ ∧ 1 + a v1 * y₁ ≠ 0 ∧ 1 + a v1 * y₂ ≠ 0 := by
    have hbad : ∃ S : Finset K, ∀ y : K, y ∉ S → 1 + a v1 * y ≠ 0 := by
      by_cases ha1 : a v1 = 0
      · exact ⟨∅, fun y _ ↦ by simp [ha1]⟩
      · refine ⟨{-(a v1)⁻¹}, fun y hy h0 ↦ hy (Finset.mem_singleton.mpr ?_)⟩
        have : a v1 * y = -1 := eq_neg_of_add_eq_zero_right h0
        calc y = (a v1)⁻¹ * (a v1 * y) := by field_simp [ha1]
          _ = -(a v1)⁻¹ := by rw [this]; ring
    obtain ⟨S, hS⟩ := hbad
    obtain ⟨y₁, hy₁⟩ := Infinite.exists_notMem_finset S
    obtain ⟨y₂, hy₂⟩ := Infinite.exists_notMem_finset (insert y₁ S)
    exact ⟨y₁, y₂, fun h ↦ hy₂ (Finset.mem_insert.mpr (Or.inl h.symm)),
      hS y₁ hy₁, hS y₂ fun h ↦ hy₂ (Finset.mem_insert_of_mem h)⟩
  obtain ⟨x₁, x₂, hx12, hgx1, hgx2⟩ := hex_x
  obtain ⟨y₁, y₂, hy12, hgy1, hgy2⟩ := hex_y
  have e11 := hbil_open x₁ y₁ hgx1 hgy1
  have e12 := hbil_open x₁ y₂ hgx1 hgy2
  have e21 := hbil_open x₂ y₁ hgx2 hgy1
  have e22 := hbil_open x₂ y₂ hgx2 hgy2
  change bil c1 x₁ y₁ = bil c2 x₁ y₁ at e11
  change bil c1 x₁ y₂ = bil c2 x₁ y₂ at e12
  change bil c1 x₂ y₁ = bil c2 x₂ y₁ at e21
  change bil c1 x₂ y₂ = bil c2 x₂ y₂ at e22
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have hdy : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy12
  have hc0 : c1 0 = c2 0 := by
    have h := (by simp only [bil] at e11 e12 e21 e22; linear_combination e11 - e12 - e21 + e22 :
      (x₁ - x₂) * (y₁ - y₂) * (c1 0 - c2 0) = 0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hdx hdy))
  have hc1 : c1 1 = c2 1 := by
    have h := (by simp only [bil] at e11 e21; linear_combination (e11 - e21) - (x₁ - x₂) * y₁ * hc0 :
      (x₁ - x₂) * (c1 1 - c2 1) = 0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hdx)
  have hc2 : c1 2 = c2 2 := by
    have h := (by simp only [bil] at e11 e12; linear_combination (e11 - e12) - x₁ * (y₁ - y₂) * hc0 :
      (y₁ - y₂) * (c1 2 - c2 2) = 0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hdy)
  have hc3 : c1 3 = c2 3 := by
    simp only [bil] at e11
    linear_combination e11 - x₁ * y₁ * hc0 - x₁ * hc1 - y₁ * hc2
  intro x y
  change bil c1 x y = bil c2 x y
  dsimp only [bil]
  rw [hc0, hc1, hc2, hc3]

/-- Polynomial expression for the `k`-th entry of `edgeCoeffs d w Q f` as a polynomial in `f : Vertex 4 → K`. -/
private noncomputable def edgeCoeffPoly (d : Fin 4) (w : Vertex 3)
    (Q : MvPolynomial (Vertex 4) K) (k : Fin 4) : MvPolynomial (Vertex 4) K :=
  let v0 : Vertex 4 := Fin.insertNth d false w
  let v1 : Vertex 4 := Fin.insertNth d true w
  let atVal (b0 b1 : K) : MvPolynomial (Vertex 4) K :=
    aeval (fun u : Vertex 4 ↦ if u = v1 then C b1 else if u = v0 then C b0 else X u) Q
  match k with
  | 0 => atVal 1 1 - atVal 1 0 - atVal 0 1 + atVal 0 0
  | 1 => atVal 1 0 - atVal 0 0
  | 2 => atVal 0 1 - atVal 0 0
  | 3 => atVal 0 0

private theorem eval_edgeCoeffPoly (d : Fin 4) (w : Vertex 3)
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsMultiAffine Q) (f : Vertex 4 → K) (k : Fin 4) :
    eval f (edgeCoeffPoly d w Q k) = edgeCoeffs d w Q f k := by
  let v0 : Vertex 4 := Fin.insertNth d false w
  let v1 : Vertex 4 := Fin.insertNth d true w
  have hne : v0 ≠ v1 := by intro h; simpa [v0, v1] using congrFun h d
  have hat : ∀ b0 b1 : K,
      eval f (aeval (fun u : Vertex 4 ↦ if u = v1 then C b1 else if u = v0 then C b0 else X u) Q) =
        bil (edgeCoeffs d w Q f) b0 b1 := by
    intro b0 b1
    have h1 := (edgeBilinear_eval d w Q (hQ _) (hQ _)).1 f ![b0, b1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [← h1]
    have hev : ∀ P : MvPolynomial (Vertex 4) K,
        eval f (aeval (fun u : Vertex 4 ↦ if u = v1 then C b1 else if u = v0 then C b0 else X u) P) =
        eval (fun u ↦ eval f (if u = v1 then C b1 else if u = v0 then C b0 else X u)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p u hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
    rw [hev Q]
    refine congrArg (fun g ↦ eval g Q) (funext fun u ↦ ?_)
    by_cases hu1 : u = v1
    · subst hu1; simp [replaceEdge, v1]
    · by_cases hu0 : u = v0
      · subst hu0; simp [replaceEdge, v0, v1, hne]
      · simp [replaceEdge, v0, v1, hu0, hu1]
  dsimp only [v0, v1] at hat
  fin_cases k <;> (simp only [edgeCoeffPoly, map_add, map_sub, hat, bil]; ring_nf; rfl)

/-- **Preservation of `EdgeSectionMinorsZero` under arbitrary coordinate-wise `mobiusLevel a`!** -/
theorem edgeSectionMinorsZero_mobiusLevel [Infinite K] (a : Vertex 4 → K)
    {P : MvPolynomial (Vertex 4) K} (hP : P ≠ 0) (hMA : IsMultiAffine P)
    (d : Fin 4) (w : Vertex 3) (hm : EdgeSectionMinorsZero P d w) :
    EdgeSectionMinorsZero (mobiusLevel a P) d w := by
  obtain ⟨u, v, _, hpencil⟩ := exists_edgeSectionPencil_of_minors d w hP (hMA _) (hMA _) hm
  let v0 : Vertex 4 := Fin.insertNth d false w
  let v1 : Vertex 4 := Fin.insertNth d true w
  let u' := mobiusEdgeMap (a v0) (a v1) u
  let v' := mobiusEdgeMap (a v0) (a v1) v
  have hQMA := degreeOf_mobiusLevel_le_one a P
  -- Prove each of the 4 minors vanishes as a polynomial in `Fin 3 × Vertex 4` via Zariski density!
  have hminor : ∀ (p q r : Fin 4) (f : Fin 3 → Vertex 4 → K),
      coefficientMinor (fun i ↦ edgeCoeffs d w (mobiusLevel a P) (f i)) p q r = 0 := by
    intro p q r f
    -- Build the polynomial `M : MvPolynomial (Fin 3 × Vertex 4) K` representing the minor!
    let emb (i : Fin 3) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Fin 3 × Vertex 4) K :=
      aeval (fun z : Vertex 4 ↦ X (i, z))
    let E (i : Fin 3) (k : Fin 4) : MvPolynomial (Fin 3 × Vertex 4) K :=
      emb i (edgeCoeffPoly d w (mobiusLevel a P) k)
    let M : MvPolynomial (Fin 3 × Vertex 4) K :=
      E 0 p * (E 1 q * E 2 r - E 1 r * E 2 q) -
      E 0 q * (E 1 p * E 2 r - E 1 r * E 2 p) +
      E 0 r * (E 1 p * E 2 q - E 1 q * E 2 p)
    let G : MvPolynomial (Fin 3 × Vertex 4) K :=
      ∏ i : Fin 3, ∏ z ∈ (Finset.univ.erase v0).erase v1, (1 + C (a z) * X (i, z))
    have hGne : G ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (0 : Fin 3 × Vertex 4 → K)) h0
      simp [G] at hev
    have hEvalE : ∀ (g : Fin 3 × Vertex 4 → K) (i : Fin 3) (k : Fin 4),
        eval g (E i k) = edgeCoeffs d w (mobiusLevel a P) (fun z ↦ g (i, z)) k := by
      intro g i k
      rw [← eval_edgeCoeffPoly d w hQMA (fun z ↦ g (i, z)) k]
      dsimp only [E, emb]
      induction edgeCoeffPoly d w (mobiusLevel a P) k using MvPolynomial.induction_on with
      | C c => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | mul_X x z hx => rw [map_mul, map_mul, map_mul, hx, aeval_X, eval_X, eval_X]
    have hEvalM : ∀ g : Fin 3 × Vertex 4 → K,
        eval g M = coefficientMinor (fun i ↦ edgeCoeffs d w (mobiusLevel a P) (fun z ↦ g (i, z))) p q r := by
      intro g
      simp only [M, map_add, map_sub, map_mul, hEvalE, coefficientMinor, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hM0 : M = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGne fun g hg ↦ ?_
      rw [hEvalM]
      have hgz : ∀ (i : Fin 3) (z : Vertex 4), z ≠ v0 → z ≠ v1 → 1 + a z * g (i, z) ≠ 0 := by
        intro i z hz0 hz1
        simp only [G, map_prod, map_add, map_one, map_mul, eval_C, eval_X,
          Finset.prod_ne_zero_iff] at hg
        exact hg i (Finset.mem_univ i) z (Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩⟩)
      have hspan : ∀ i : Fin 3, ∃ α β : K,
          edgeCoeffs d w (mobiusLevel a P) (fun z ↦ g (i, z)) = α • u' + β • v' := by
        intro i
        obtain ⟨α, β, hαβ⟩ := hpencil (fun z ↦ g (i, z) / (1 + a z * g (i, z)))
        let prodOff : K := ∏ z ∈ (Finset.univ.erase v0).erase v1, (1 + a z * g (i, z))
        refine ⟨prodOff * α, prodOff * β, ?_⟩
        have hec : edgeCoeffs d w P (fun z ↦ g (i, z) / (1 + a z * g (i, z))) = α • u + β • v := by
          apply bil_eq_iff_vec_eq; intro x y
          have hL := (edgeBilinear_eval d w P (hMA _) (hMA _)).1 (fun z ↦ g (i, z) / (1 + a z * g (i, z))) ![x, y]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hL
          have hR := congrArg (MvPolynomial.eval ![x, y]) hαβ
          rw [eval_edgeRestrict] at hR
          rw [← hL, hR]
          simp only [map_add, map_mul, eval_C, eval_bilinearPoly, bil, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [edgeCoeffs_mobiusLevel a hMA d w (fun z ↦ g (i, z)) (hgz i), hec,
          mobiusEdgeMap_add, mobiusEdgeMap_smul, mobiusEdgeMap_smul, smul_add, smul_smul, smul_smul]
      choose α β hαβ using hspan
      have hceq : (fun i ↦ edgeCoeffs d w (mobiusLevel a P) (fun z ↦ g (i, z))) =
          fun i ↦ α i • u' + β i • v' := funext hαβ
      rw [hceq]
      exact coefficientMinor_eq_zero_of_two_span u' v' α β p q r
    have hfinal := congrArg (MvPolynomial.eval (fun iz : Fin 3 × Vertex 4 ↦ f iz.1 iz.2)) hM0
    rw [hEvalM, map_zero] at hfinal
    exact hfinal
  intro f
  exact ⟨hminor 1 2 3 f, hminor 0 1 3 f, hminor 0 2 3 f, hminor 0 1 2 f⟩

/-- **Unified `E1Edge` exclusion criterion under `mobiusLevel`**:
if `Plo` is irreducible, multiaffine, full-support, and satisfies `E1Edge (polyFn Plo)`, and
`mobiusLevel a Plo = Q` for some nonzero multiaffine `Q` with `∃ d, ∀ w, EdgeSectionMinorsZero Q d w`,
then `False`! -/
theorem not_e1Edge_of_mobiusLevel_edgeSectionMinorsZero [IsAlgClosed K] [CharZero K]
    (a : Vertex 4 → K) {Plo Q : MvPolynomial (Vertex 4) K}
    (hLoIrr : Irreducible Plo) (hLoMA : IsMultiAffine Plo) (hLoFS : FullSupport Plo)
    (hLoE1 : E1Edge (polyFn Plo))
    (hQne : Q ≠ 0) (hQMA : IsMultiAffine Q)
    (heq : mobiusLevel a Plo = Q)
    (hmin : ∃ d : Fin 4, ∀ w : Vertex 3, EdgeSectionMinorsZero Q d w) :
    False := by
  have hPlo_eq : Plo = mobiusLevel (-a) Q := by
    rw [← heq, mobiusLevel_neg_cancel a hLoMA]
  obtain ⟨d, hd⟩ := hmin
  have hE1_min := (e1Edge_iff_sectionMinors hLoIrr hLoMA hLoFS).mp hLoE1 d
  obtain ⟨w, hw⟩ := hE1_min
  apply hw
  rw [hPlo_eq]
  exact edgeSectionMinorsZero_mobiusLevel (-a) hQne hQMA d w (hd w)

/-- Immediate corollary: no irreducible full-support `E1Edge` polynomial can be a `mobiusLevel`
image of `linPolySegre r`! -/
theorem not_e1Edge_of_mobiusLevel_linPolySegre [IsAlgClosed K] [CharZero K]
    (a : Vertex 4 → K) (r : Fin 4 → K) {Plo : MvPolynomial (Vertex 4) K}
    (hLoIrr : Irreducible Plo) (hLoMA : IsMultiAffine Plo) (hLoFS : FullSupport Plo)
    (hLoE1 : E1Edge (polyFn Plo))
    (heq : mobiusLevel a Plo = linPolySegre r) :
    False := by
  have hQne : linPolySegre r ≠ 0 := by
    intro h0
    have := eval_zero_pderiv_linPolySegre r top4V
    rw [h0, map_zero, map_zero, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top] at this
    exact zero_ne_one this
  exact not_e1Edge_of_mobiusLevel_edgeSectionMinorsZero a hLoIrr hLoMA hLoFS hLoE1
    hQne (degreeOf_linPolySegre_le_one r) heq ⟨0, edgeSectionMinorsZero_linPolySegre r 0⟩

end SixLevelGauge

end IntegrableSystems.BHCC.GlobalO1Branch1
