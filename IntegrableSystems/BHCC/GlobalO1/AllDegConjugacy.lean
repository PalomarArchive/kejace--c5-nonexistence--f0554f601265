module

public import IntegrableSystems.BHCC.GlobalO1.AllDegDefs
public import IntegrableSystems.BHCC.Quadric.EqualGradConjugacy

/-!
# All-degree affine conjugacy, E1-edge transport, and two-point similarity

This module extends `Quadric.EqualGradConjugacy` to **arbitrary degree `d ≤ 16`** and
proves exact `E1Edge` / `IsBHCCPoly` invariance under:

1. Nonzero scalar rescaling (`e1Edge_C_mul_iff`, `isBHCCPoly_C_mul_iff`).
2. Corner reversal `complementPoly` (`e1Edge_complementPoly_iff`, `isBHCCPoly_complementPoly_iff`).
3. Arbitrary invertible coordinate-wise affine substitutions `AffineCubeConjugacy.substitute`
   (`e1Edge_substitute_iff`, `allDegCandidate_of_face_affine`, `isBHCCPoly_of_face_affine`).
4. All-degree constant-root translation (`exists_zeroRegularConstantRoot_of_hasRegularConstantRoot`,
   proving `RegConstRootExclusionHyp K ↔ ZeroRegConstRootExclusionHyp K`).
5. All-degree generalized two-point similarity conjugacy (`exists_regularConstantRoot_of_similarity`):
   whenever a layered pair `(X, Y)` satisfies `P(X) = 0`, `(∂_T P)(X) ≠ 0`, and
   `P(Y + c z) = μ P(X + z)` for nonzero `c, μ` (which holds automatically for quadrics
   with proportional gradients, and in arbitrary degree for constant translations and
   similarity symmetries), `P` conjugates to an `AllDegCandidate Q` with a regular constant
   root at `0`, preserving `totalDegree`, `E1Edge`, and `IsBHCCPoly`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function BilinearRank
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric

section EdgeMinorsTransport

variable {K : Type*} [Field K]

/-- Any three coefficient rows lying in a 2-element span `{u, v}` have all maximal
`3 × 3` minors equal to zero. -/
theorem coefficientMinor_eq_zero_of_two_span (u v : Fin 4 → K)
    (α β : Fin 3 → K) (a b d : Fin 4) :
    coefficientMinor (fun i ↦ α i • u + β i • v) a b d = 0 := by
  simp only [coefficientMinor, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Equality of bilinear coefficient vectors from equality of `bil` on all `(x, y) ∈ K²`. -/
theorem bil_eq_iff_vec_eq {c₁ c₂ : Fin 4 → K}
    (h : ∀ x y : K, bil c₁ x y = bil c₂ x y) : c₁ = c₂ := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [bil, mul_zero, add_zero, zero_add, mul_one] at h00 h10 h01 h11
  funext k
  fin_cases k
  · show c₁ 0 = c₂ 0; linear_combination h11 - h10 - h01 + h00
  · show c₁ 1 = c₂ 1; linear_combination h10 - h00
  · show c₁ 2 = c₂ 2; linear_combination h01 - h00
  · exact h00

/-- Linear transformation of edge bilinear coefficients under `x ↦ s₀ x + t₀, y ↦ s₁ y + t₁`. -/
def affineEdgeMap (s₀ t₀ s₁ t₁ : K) (c : Fin 4 → K) : Fin 4 → K :=
  ![s₀ * s₁ * c 0,
    s₀ * t₁ * c 0 + s₀ * c 1,
    t₀ * s₁ * c 0 + s₁ * c 2,
    t₀ * t₁ * c 0 + t₀ * c 1 + t₁ * c 2 + c 3]

theorem bil_affineEdgeMap (s₀ t₀ s₁ t₁ : K) (c : Fin 4 → K) (x y : K) :
    bil (affineEdgeMap s₀ t₀ s₁ t₁ c) x y = bil c (s₀ * x + t₀) (s₁ * y + t₁) := by
  simp only [bil, affineEdgeMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem affineEdgeMap_add (s₀ t₀ s₁ t₁ : K) (u v : Fin 4 → K) :
    affineEdgeMap s₀ t₀ s₁ t₁ (u + v) =
      affineEdgeMap s₀ t₀ s₁ t₁ u + affineEdgeMap s₀ t₀ s₁ t₁ v := by
  funext k; fin_cases k <;> simp [affineEdgeMap] <;> ring

theorem affineEdgeMap_smul (s₀ t₀ s₁ t₁ α : K) (u : Fin 4 → K) :
    affineEdgeMap s₀ t₀ s₁ t₁ (α • u) = α • affineEdgeMap s₀ t₀ s₁ t₁ u := by
  funext k; fin_cases k <;> simp [affineEdgeMap] <;> ring

private theorem degreeOf_substitute_le_allDeg (scale shift : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (AffineCubeConjugacy.substitute scale shift P).degreeOf v ≤ P.degreeOf v := by
  classical
  have hsub : AffineCubeConjugacy.substitute scale shift P =
      ∑ m ∈ P.support, aeval (fun u ↦ C (scale u) * X u + C (shift u)) (monomial m (P.coeff m)) := by
    conv_lhs => rw [show AffineCubeConjugacy.substitute scale shift P =
      aeval (fun u ↦ C (scale u) * X u + C (shift u)) P from rfl, P.as_sum, map_sum]
  rw [hsub]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v m.support _).trans ?_
  have hterm : ∀ u ∈ m.support,
      ((C (scale u) * X u + C (shift u)) ^ m u).degreeOf v ≤ if u = v then m u else 0 := by
    intro u _
    refine (degreeOf_pow_le v _ (m u)).trans ?_
    have hlin : (C (scale u) * X u + C (shift u) : MvPolynomial (Vertex 4) K).degreeOf v ≤
        if u = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
      refine (degreeOf_mul_le v _ _).trans ?_
      rw [degreeOf_C, zero_add, degreeOf_X]
      by_cases h : u = v <;> simp [h, Ne.symm]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at hlin ⊢
      simpa using Nat.mul_le_mul_left (m v) hlin
    · simp only [huv, ↓reduceIte] at hlin ⊢
      simpa using Nat.mul_le_mul_left (m u) hlin
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum : ∑ u ∈ m.support, (if u = v then m u else 0) = m v := by
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hv).symm
  rw [hsum]
  exact monomial_le_degreeOf v hm

/-- Coordinate-wise affine substitution acts on `edgeCoeffs` via `affineEdgeMap` on the two
edge endpoints and direct affine reparametrization on the 14 off-edge coordinates. -/
theorem edgeCoeffs_substitute (scale shift : Vertex 4 → K)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) :
    edgeCoeffs d w (AffineCubeConjugacy.substitute scale shift P) f =
      affineEdgeMap
        (scale (Fin.insertNth d false w)) (shift (Fin.insertNth d false w))
        (scale (Fin.insertNth d true w)) (shift (Fin.insertNth d true w))
        (edgeCoeffs d w P (fun v ↦ scale v * f v + shift v)) := by
  have hQMA : IsMultiAffine (AffineCubeConjugacy.substitute scale shift P) := fun v ↦
    (degreeOf_substitute_le_allDeg scale shift P v).trans (hMA v)
  apply bil_eq_iff_vec_eq
  intro x y
  rw [bil_affineEdgeMap]
  have h1 : eval (replaceEdge d w f ![x, y]) (AffineCubeConjugacy.substitute scale shift P) =
      bil (edgeCoeffs d w (AffineCubeConjugacy.substitute scale shift P) f) x y :=
    (edgeBilinear_eval d w (AffineCubeConjugacy.substitute scale shift P)
      (hQMA _) (hQMA _)).1 f ![x, y]
  have h2 : eval (replaceEdge d w (fun v ↦ scale v * f v + shift v)
        ![scale (Fin.insertNth d false w) * x + shift (Fin.insertNth d false w),
          scale (Fin.insertNth d true w) * y + shift (Fin.insertNth d true w)]) P =
      bil (edgeCoeffs d w P (fun v ↦ scale v * f v + shift v))
        (scale (Fin.insertNth d false w) * x + shift (Fin.insertNth d false w))
        (scale (Fin.insertNth d true w) * y + shift (Fin.insertNth d true w)) :=
    (edgeBilinear_eval d w P (hMA _) (hMA _)).1
      (fun v ↦ scale v * f v + shift v)
      ![scale (Fin.insertNth d false w) * x + shift (Fin.insertNth d false w),
        scale (Fin.insertNth d true w) * y + shift (Fin.insertNth d true w)]
  rw [← h1, ← h2, AffineCubeConjugacy.eval_substitute]
  refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
  have hne : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := by
    intro h; simpa using congrFun h d
  by_cases hv1 : v = Fin.insertNth d true w
  · subst hv1; simp [replaceEdge]
  · by_cases hv0 : v = Fin.insertNth d false w
    · subst hv0; simp [replaceEdge, hne]
    · simp [replaceEdge, hv0, hv1]

/-- Any coordinate-wise affine substitution preserves `EdgeSectionMinorsZero` in one direction. -/
theorem edgeSectionMinorsZero_substitute [Infinite K] (scale shift : Vertex 4 → K)
    {P : MvPolynomial (Vertex 4) K} (hP : P ≠ 0) (hMA : IsMultiAffine P)
    (d : Fin 4) (w : Vertex 3) (hm : EdgeSectionMinorsZero P d w) :
    EdgeSectionMinorsZero (AffineCubeConjugacy.substitute scale shift P) d w := by
  obtain ⟨u, v, _, hpencil⟩ := exists_edgeSectionPencil_of_minors d w hP (hMA _) (hMA _) hm
  let s₀ := scale (Fin.insertNth d false w)
  let t₀ := shift (Fin.insertNth d false w)
  let s₁ := scale (Fin.insertNth d true w)
  let t₁ := shift (Fin.insertNth d true w)
  let u' := affineEdgeMap s₀ t₀ s₁ t₁ u
  let v' := affineEdgeMap s₀ t₀ s₁ t₁ v
  intro f
  have hspan (i : Fin 3) : ∃ α β : K,
      edgeCoeffs d w (AffineCubeConjugacy.substitute scale shift P) (f i) = α • u' + β • v' := by
    obtain ⟨α, β, hαβ⟩ := hpencil (fun x ↦ scale x * f i x + shift x)
    refine ⟨α, β, ?_⟩
    have hec : edgeCoeffs d w P (fun x ↦ scale x * f i x + shift x) = α • u + β • v := by
      apply bil_eq_iff_vec_eq
      intro x y
      have hL : eval (replaceEdge d w (fun z ↦ scale z * f i z + shift z) ![x, y]) P =
          bil (edgeCoeffs d w P (fun z ↦ scale z * f i z + shift z)) x y :=
        (edgeBilinear_eval d w P (hMA _) (hMA _)).1 (fun z ↦ scale z * f i z + shift z) ![x, y]
      have hR := congrArg (MvPolynomial.eval ![x, y]) hαβ
      rw [eval_edgeRestrict] at hR
      rw [← hL, hR]
      simp only [map_add, map_mul, eval_C, eval_bilinearPoly, bil, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [edgeCoeffs_substitute scale shift hMA d w (f i), hec,
      affineEdgeMap_add, affineEdgeMap_smul, affineEdgeMap_smul]
  choose α β hαβ using hspan
  have hceq : (fun i ↦ edgeCoeffs d w (AffineCubeConjugacy.substitute scale shift P) (f i)) =
      (fun i ↦ α i • u' + β i • v') := funext hαβ
  dsimp only
  rw [hceq]
  exact ⟨coefficientMinor_eq_zero_of_two_span u' v' α β 1 2 3,
    coefficientMinor_eq_zero_of_two_span u' v' α β 0 1 3,
    coefficientMinor_eq_zero_of_two_span u' v' α β 0 2 3,
    coefficientMinor_eq_zero_of_two_span u' v' α β 0 1 2⟩

/-- Degree and polynomial-class preservation for `AffineCubeConjugacy.substitute` with nonzero scales. -/
theorem degreeOf_substitute_eq_allDeg (scale shift : Vertex 4 → K)
    (hscale : ∀ v, scale v ≠ 0) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (AffineCubeConjugacy.substitute scale shift P).degreeOf v = P.degreeOf v := by
  apply le_antisymm (degreeOf_substitute_le_allDeg scale shift P v)
  have hinv := (affineSubstEquiv scale shift hscale).symm_apply_apply P
  have hback := degreeOf_substitute_le_allDeg (fun u ↦ (scale u)⁻¹)
    (fun u ↦ -(scale u)⁻¹ * shift u) (AffineCubeConjugacy.substitute scale shift P) v
  change ((affineSubstEquiv scale shift hscale).symm
    (affineSubstEquiv scale shift hscale P)).degreeOf v ≤ _ at hback
  rwa [hinv] at hback

theorem totalDegree_substitute_eq_allDeg (scale shift : Vertex 4 → K)
    (hscale : ∀ v, scale v ≠ 0) (P : MvPolynomial (Vertex 4) K) :
    (AffineCubeConjugacy.substitute scale shift P).totalDegree = P.totalDegree := by
  classical
  have hle : ∀ (sc sh : Vertex 4 → K) (Q : MvPolynomial (Vertex 4) K),
      (AffineCubeConjugacy.substitute sc sh Q).totalDegree ≤ Q.totalDegree := by
    intro sc sh Q
    have hsub : AffineCubeConjugacy.substitute sc sh Q =
        ∑ m ∈ Q.support, aeval (fun u ↦ C (sc u) * X u + C (sh u)) (monomial m (Q.coeff m)) := by
      conv_lhs => rw [show AffineCubeConjugacy.substitute sc sh Q =
        aeval (fun u ↦ C (sc u) * X u + C (sh u)) Q from rfl, Q.as_sum, map_sum]
    rw [hsub]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [aeval_monomial, algebraMap_eq]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    have hterm : ∀ u ∈ m.support, ((C (sc u) * X u + C (sh u)) ^ m u).totalDegree ≤ m u := by
      intro u _
      refine (totalDegree_pow _ _).trans ?_
      have hlin : (C (sc u) * X u + C (sh u) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
        exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      simpa using Nat.mul_le_mul_left (m u) hlin
    exact (Finset.sum_le_sum hterm).trans (le_totalDegree hm)
  apply le_antisymm (hle scale shift P)
  have hinv := (affineSubstEquiv scale shift hscale).symm_apply_apply P
  have hback := hle (fun u ↦ (scale u)⁻¹) (fun u ↦ -(scale u)⁻¹ * shift u)
    (AffineCubeConjugacy.substitute scale shift P)
  change ((affineSubstEquiv scale shift hscale).symm
    (affineSubstEquiv scale shift hscale P)).totalDegree ≤ _ at hback
  rwa [hinv] at hback

/-- Invertible coordinate-wise affine substitution preserves `EdgeSectionMinorsZero` iff. -/
theorem edgeSectionMinorsZero_substitute_iff [Infinite K] (scale shift : Vertex 4 → K)
    (hscale : ∀ v, scale v ≠ 0) {P : MvPolynomial (Vertex 4) K} (hP : P ≠ 0)
    (hMA : IsMultiAffine P) (d : Fin 4) (w : Vertex 3) :
    EdgeSectionMinorsZero (AffineCubeConjugacy.substitute scale shift P) d w ↔
      EdgeSectionMinorsZero P d w := by
  constructor
  · intro hm
    have hQne : AffineCubeConjugacy.substitute scale shift P ≠ 0 := by
      intro h0
      have hinv := (affineSubstEquiv scale shift hscale).symm_apply_apply P
      change (affineSubstEquiv scale shift hscale).symm
        (AffineCubeConjugacy.substitute scale shift P) = P at hinv
      rw [h0, map_zero] at hinv
      exact hP hinv.symm
    have hQMA : IsMultiAffine (AffineCubeConjugacy.substitute scale shift P) := fun v ↦ by
      rw [degreeOf_substitute_eq_allDeg scale shift hscale]; exact hMA v
    have hback := edgeSectionMinorsZero_substitute
      (fun u ↦ (scale u)⁻¹) (fun u ↦ -(scale u)⁻¹ * shift u) hQne hQMA d w hm
    have hinv := (affineSubstEquiv scale shift hscale).symm_apply_apply P
    change AffineCubeConjugacy.substitute (fun u ↦ (scale u)⁻¹)
      (fun u ↦ -(scale u)⁻¹ * shift u)
      (AffineCubeConjugacy.substitute scale shift P) = P at hinv
    rwa [hinv] at hback
  · exact edgeSectionMinorsZero_substitute scale shift hP hMA d w

/-- **All-degree `E1Edge` invariance under arbitrary invertible coordinate-wise affine
substitutions** (uses `e1Edge_iff_sectionMinors`; no degree bound!). -/
theorem e1Edge_substitute_iff [IsAlgClosed K] [CharZero K] (scale shift : Vertex 4 → K)
    (hscale : ∀ v, scale v ≠ 0) {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hMA : IsMultiAffine P) (hFS : FullSupport P) :
    E1Edge (polyFn (AffineCubeConjugacy.substitute scale shift P)) ↔ E1Edge (polyFn P) := by
  have hQIrr : Irreducible (AffineCubeConjugacy.substitute scale shift P) :=
    hIrr.map (affineSubstEquiv scale shift hscale).toMulEquiv
  have hQMA : IsMultiAffine (AffineCubeConjugacy.substitute scale shift P) := fun v ↦ by
    rw [degreeOf_substitute_eq_allDeg scale shift hscale]; exact hMA v
  have hQFS : FullSupport (AffineCubeConjugacy.substitute scale shift P) := fun v ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_substitute_eq_allDeg scale shift hscale]
    exact mem_vars_iff_degreeOf_ne_zero.mp (hFS v)
  rw [e1Edge_iff_sectionMinors hQIrr hQMA hQFS, e1Edge_iff_sectionMinors hIrr hMA hFS]
  refine forall_congr' fun d ↦ exists_congr fun w ↦ not_congr ?_
  exact edgeSectionMinorsZero_substitute_iff scale shift hscale hIrr.ne_zero hMA d w

/-- `E1Edge` invariance under nonzero scalar rescaling. -/
theorem e1Edge_C_mul_iff [IsAlgClosed K] [CharZero K] {s : K} (hs : s ≠ 0)
    {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hMA : IsMultiAffine P) (hFS : FullSupport P) :
    E1Edge (polyFn (C s * P)) ↔ E1Edge (polyFn P) := by
  have hQIrr : Irreducible (C s * P) := by
    have hu : Associated (C s * P) P := by
      refine ⟨Units.map C.toMonoidHom (Units.mk0 s⁻¹ (inv_ne_zero hs)), ?_⟩
      show (C s * P) * C s⁻¹ = P
      rw [mul_comm (C s) P, mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one]
    exact hu.irreducible_iff.mpr hIrr
  have hQMA : IsMultiAffine (C s * P) := isMultiAffine_C_mul s hMA
  have hQFS : FullSupport (C s * P) := fun v ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hdeg : (C s * P).degreeOf v = P.degreeOf v := by
      rw [degreeOf_mul_eq (by simp [hs]) hIrr.ne_zero, degreeOf_C, zero_add]
    rw [hdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp (hFS v)
  rw [e1Edge_iff_sectionMinors hQIrr hQMA hQFS, e1Edge_iff_sectionMinors hIrr hMA hFS]
  refine forall_congr' fun d ↦ exists_congr fun w ↦ not_congr ?_
  have hec : ∀ f : Vertex 4 → K, edgeCoeffs d w (C s * P) f = s • edgeCoeffs d w P f := by
    intro f
    apply bil_eq_iff_vec_eq
    intro x y
    have h1 : eval (replaceEdge d w f ![x, y]) (C s * P) = bil (edgeCoeffs d w (C s * P) f) x y :=
      (edgeBilinear_eval d w (C s * P) (hQMA _) (hQMA _)).1 f ![x, y]
    have h2 : eval (replaceEdge d w f ![x, y]) P = bil (edgeCoeffs d w P f) x y :=
      (edgeBilinear_eval d w P (hMA _) (hMA _)).1 f ![x, y]
    rw [← h1, map_mul, eval_C, h2]
    simp only [bil, Pi.smul_apply, smul_eq_mul]
    ring
  have hmin (f : Fin 3 → Vertex 4 → K) (a b c : Fin 4) :
      coefficientMinor (fun i ↦ edgeCoeffs d w (C s * P) (f i)) a b c =
        s ^ 3 * coefficientMinor (fun i ↦ edgeCoeffs d w P (f i)) a b c := by
    simp only [hec, coefficientMinor, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    ring
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  refine forall_congr' fun f ↦ ?_
  simp only [hmin, mul_eq_zero, hs3, false_or]

/-- `IsBHCCPoly` invariance under nonzero scalar rescaling. -/
theorem isBHCCPoly_C_mul_iff [IsAlgClosed K] [CharZero K] {s : K} (hs : s ≠ 0)
    {P : MvPolynomial (Vertex 4) K} :
    IsBHCCPoly (C s * P) ↔ IsBHCCPoly P := by
  constructor
  · intro h
    obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
    have hinv : C s⁻¹ * (C s * P) = P := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
    have hC' := allDegCandidate_C_mul (inv_ne_zero hs) hC
    have hE' := (e1Edge_C_mul_iff (inv_ne_zero hs) hC.irreducible hC.multiAffine hC.fullSupport).mpr hE
    rw [hinv] at hC' hE'
    exact isBHCCPoly_of_allDegCandidate hC' hE'
  · intro h
    obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
    exact isBHCCPoly_of_allDegCandidate (allDegCandidate_C_mul hs hC)
      ((e1Edge_C_mul_iff hs hC.irreducible hC.multiAffine hC.fullSupport).mpr hE)

/-- Swap the two edge endpoints `x ↔ y` on bilinear coefficients: `(c₀, c₁, c₂, c₃) ↦ (c₀, c₂, c₁, c₃)`. -/
def swapEdgeMap (c : Fin 4 → K) : Fin 4 → K := ![c 0, c 2, c 1, c 3]

theorem bil_swapEdgeMap (c : Fin 4 → K) (x y : K) :
    bil (swapEdgeMap c) x y = bil c y x := by
  simp only [bil, swapEdgeMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem edgeCoeffs_complementPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) :
    edgeCoeffs d w (complementPoly P) f =
      swapEdgeMap (edgeCoeffs d (vertexComplement w) P (fun v ↦ f (vertexComplement v))) := by
  have hQMA : IsMultiAffine (complementPoly P) := isMultiAffine_complementPoly hMA
  apply bil_eq_iff_vec_eq
  intro x y
  rw [bil_swapEdgeMap]
  have h1 : eval (replaceEdge d w f ![x, y]) (complementPoly P) =
      bil (edgeCoeffs d w (complementPoly P) f) x y :=
    (edgeBilinear_eval d w (complementPoly P) (hQMA _) (hQMA _)).1 f ![x, y]
  have h2 : eval (replaceEdge d (vertexComplement w) (fun v ↦ f (vertexComplement v)) ![y, x]) P =
      bil (edgeCoeffs d (vertexComplement w) P (fun v ↦ f (vertexComplement v))) y x :=
    (edgeBilinear_eval d (vertexComplement w) P (hMA _) (hMA _)).1
      (fun v ↦ f (vertexComplement v)) ![y, x]
  rw [← h1, ← h2, eval_complementPoly]
  refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ ?_)
  have hcomp_ins (b : Bool) :
      vertexComplement (Fin.insertNth d b w) = Fin.insertNth d (!b) (vertexComplement w) := by
    funext k
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove d k <;> simp [vertexComplement]
  have hne : (Fin.insertNth d false (vertexComplement w) : Vertex 4) ≠
      Fin.insertNth d true (vertexComplement w) := by
    intro h; simpa using congrFun h d
  by_cases hv1 : v = Fin.insertNth d true (vertexComplement w)
  · subst hv1
    have hc : vertexComplement (Fin.insertNth d true (vertexComplement w)) =
        Fin.insertNth d false w := by
      have := congrArg vertexComplement (hcomp_ins false)
      simpa using this.symm
    have hne' : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := by
      intro h; simpa using congrFun h d
    simp [replaceEdge, hc, hne']
  · by_cases hv0 : v = Fin.insertNth d false (vertexComplement w)
    · subst hv0
      have hc : vertexComplement (Fin.insertNth d false (vertexComplement w)) =
          Fin.insertNth d true w := by
        have := congrArg vertexComplement (hcomp_ins true)
        simpa using this.symm
      simp [replaceEdge, hc, hne]
    · have h1' : vertexComplement v ≠ Fin.insertNth d true w := by
        intro h; apply hv0
        have := congrArg vertexComplement h
        simpa [hcomp_ins true] using this
      have h0' : vertexComplement v ≠ Fin.insertNth d false w := by
        intro h; apply hv1
        have := congrArg vertexComplement h
        simpa [hcomp_ins false] using this
      simp [replaceEdge, hv1, hv0, h1', h0']

/-- Corner reversal `complementPoly` preserves `E1Edge` in arbitrary degree. -/
theorem e1Edge_complementPoly_iff [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hMA : IsMultiAffine P) (hFS : FullSupport P) :
    E1Edge (polyFn (complementPoly P)) ↔ E1Edge (polyFn P) := by
  have hQIrr := irreducible_complementPoly hIrr
  have hQMA := isMultiAffine_complementPoly hMA
  have hQFS := fullSupport_complementPoly hFS
  rw [e1Edge_iff_sectionMinors hQIrr hQMA hQFS, e1Edge_iff_sectionMinors hIrr hMA hFS]
  have hswap (c : Fin 3 → Fin 4 → K) :
      (coefficientMinor (fun i ↦ swapEdgeMap (c i)) 1 2 3 = 0 ∧
        coefficientMinor (fun i ↦ swapEdgeMap (c i)) 0 1 3 = 0 ∧
        coefficientMinor (fun i ↦ swapEdgeMap (c i)) 0 2 3 = 0 ∧
        coefficientMinor (fun i ↦ swapEdgeMap (c i)) 0 1 2 = 0) ↔
      (coefficientMinor c 1 2 3 = 0 ∧ coefficientMinor c 0 1 3 = 0 ∧
        coefficientMinor c 0 2 3 = 0 ∧ coefficientMinor c 0 1 2 = 0) := by
    have e123 : coefficientMinor (fun i ↦ swapEdgeMap (c i)) 1 2 3 = -coefficientMinor c 1 2 3 := by
      simp [coefficientMinor, swapEdgeMap, Matrix.det_fin_three]; ring
    have e013 : coefficientMinor (fun i ↦ swapEdgeMap (c i)) 0 1 3 = coefficientMinor c 0 2 3 := by
      simp [coefficientMinor, swapEdgeMap, Matrix.det_fin_three]
    have e023 : coefficientMinor (fun i ↦ swapEdgeMap (c i)) 0 2 3 = coefficientMinor c 0 1 3 := by
      simp [coefficientMinor, swapEdgeMap, Matrix.det_fin_three]
    have e012 : coefficientMinor (fun i ↦ swapEdgeMap (c i)) 0 1 2 = -coefficientMinor c 0 1 2 := by
      simp [coefficientMinor, swapEdgeMap, Matrix.det_fin_three]; ring
    rw [e123, e013, e023, e012]
    simp only [neg_eq_zero]
    tauto
  have hmin (d : Fin 4) (w : Vertex 3) :
      EdgeSectionMinorsZero (complementPoly P) d w ↔
        EdgeSectionMinorsZero P d (vertexComplement w) := by
    constructor
    · intro hm f
      have hf := hm (fun i v ↦ f i (vertexComplement v))
      dsimp only at hf ⊢
      have harg : ∀ i : Fin 3,
          edgeCoeffs d w (complementPoly P) (fun v ↦ f i (vertexComplement v)) =
            swapEdgeMap (edgeCoeffs d (vertexComplement w) P (f i)) := fun i ↦ by
        rw [edgeCoeffs_complementPoly hMA]
        have : (fun v ↦ f i (vertexComplement (vertexComplement v))) = f i := by
          funext v; simp
        rw [this]
      simp only [harg] at hf
      exact (hswap _).mp hf
    · intro hm f
      have hf := hm (fun i v ↦ f i (vertexComplement v))
      dsimp only at hf ⊢
      simp only [edgeCoeffs_complementPoly hMA]
      exact (hswap _).mpr hf
  refine forall_congr' fun d ↦ ?_
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨vertexComplement w, mt (hmin d w).mpr hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨vertexComplement w, ?_⟩
    rw [hmin d (vertexComplement w), vertexComplement_involutive]
    exact hw

/-- **All-degree `IsBHCCPoly` invariance under corner reversal (`REV`)**. -/
theorem isBHCCPoly_complementPoly_iff [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} :
    IsBHCCPoly (complementPoly P) ↔ IsBHCCPoly P := by
  constructor
  · intro h
    obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
    have hC' := allDegCandidate_complementPoly hC
    have hE' := (e1Edge_complementPoly_iff hC.irreducible hC.multiAffine hC.fullSupport).mpr hE
    rw [complementPoly_involutive] at hC' hE'
    exact isBHCCPoly_of_allDegCandidate hC' hE'
  · intro h
    obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
    exact isBHCCPoly_of_allDegCandidate (allDegCandidate_complementPoly hC)
      ((e1Edge_complementPoly_iff hC.irreducible hC.multiAffine hC.fullSupport).mpr hE)

end EdgeMinorsTransport

section AllDegConjugacy

variable {K : Type*} [Field K]

/-- Derivative chain rule for `AffineCubeConjugacy.substitute` (public version). -/
theorem pderiv_substitute_allDeg (scale shift : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv v (AffineCubeConjugacy.substitute scale shift P) =
      C (scale v) * AffineCubeConjugacy.substitute scale shift (pderiv v P) := by
  change pderiv v (aeval (fun u ↦ C (scale u) * X u + C (shift u)) P) =
    C (scale v) * aeval (fun u ↦ C (scale u) * X u + C (shift u)) (pderiv v P)
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | mul_X p w ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, map_add, pderiv_C,
      add_zero, smul_eq_mul] at ih ⊢
    rw [ih]
    by_cases hvw : w = v
    · subst hvw; simp only [Pi.single_eq_same, mul_one, map_one]; ring
    · simp only [Pi.single_eq_of_ne hvw, mul_zero, add_zero, map_zero]; ring

/-- **General all-degree 5-cube vertex-affine transport**: if an invertible vertex-wise affine
change `(scale5, shift5)` on the 5-cube takes every face of `P` to a nonzero multiple of
`Q = substitute scale4 shift4 P` (for some invertible `scale4, shift4`), then `Q` inherits
`AllDegCandidate`, exact `totalDegree`, `E1Edge`, and `IsBHCCPoly`! -/
theorem allDegCandidate_of_face_affine {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (scale4 shift4 : Vertex 4 → K) (hscale4 : ∀ v, scale4 v ≠ 0)
    (scale5 shift5 : Vertex 5 → K) (unit : Fin 5 → Bool → K)
    (hscale5 : ∀ w, scale5 w ≠ 0) (hunit : ∀ i b, unit i b ≠ 0)
    (hface : ∀ (i : Fin 5) (b : Bool) (f : Vertex 4 → K),
      polyFn P (fun v ↦ scale5 (Fin.insertNth i b v) * f v + shift5 (Fin.insertNth i b v)) =
        unit i b * polyFn (AffineCubeConjugacy.substitute scale4 shift4 P) f) :
    AllDegCandidate (AffineCubeConjugacy.substitute scale4 shift4 P) where
  irreducible := h.irreducible.map (affineSubstEquiv scale4 shift4 hscale4).toMulEquiv
  fullSupport := fun v ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_substitute_eq_allDeg scale4 shift4 hscale4]
    exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport v)
  multiAffine := fun v ↦ by
    rw [degreeOf_substitute_eq_allDeg scale4 shift4 hscale4]
    exact h.multiAffine v
  consistent := AffineCubeConjugacy.consistent5_of_face_affine
    scale5 shift5 unit hscale5 hunit hface h.consistent

/-- **All-degree `IsBHCCPoly` transport under general 5-cube vertex-affine conjugacy**. -/
theorem isBHCCPoly_of_face_affine [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P)
    (scale4 shift4 : Vertex 4 → K) (hscale4 : ∀ v, scale4 v ≠ 0)
    (scale5 shift5 : Vertex 5 → K) (unit : Fin 5 → Bool → K)
    (hscale5 : ∀ w, scale5 w ≠ 0) (hunit : ∀ i b, unit i b ≠ 0)
    (hface : ∀ (i : Fin 5) (b : Bool) (f : Vertex 4 → K),
      polyFn P (fun v ↦ scale5 (Fin.insertNth i b v) * f v + shift5 (Fin.insertNth i b v)) =
        unit i b * polyFn (AffineCubeConjugacy.substitute scale4 shift4 P) f) :
    IsBHCCPoly (AffineCubeConjugacy.substitute scale4 shift4 P) := by
  obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
  exact isBHCCPoly_of_allDegCandidate
    (allDegCandidate_of_face_affine hC scale4 shift4 hscale4 scale5 shift5 unit hscale5 hunit hface)
    ((e1Edge_substitute_iff scale4 shift4 hscale4 hC.irreducible hC.multiAffine hC.fullSupport).mpr hE)

/-- **All-degree generalized two-point similarity conjugacy**:
given an `AllDegCandidate P` of arbitrary degree `d ≤ 16`, a layered 6-tuple `x : Fin 6 → K`,
and nonzero `c, μ : K` such that `P(X) = 0`, `(∂_T P)(X) ≠ 0`, and
`∀ z, P(Y + c z) = μ P(X + z)` (with `X = layerProfileLower x`, `Y = layerProfileUpper x`),
the affine conjugate `Q = substitute (fun v ↦ c ^ |v|) X P` is an `AllDegCandidate` with a
regular constant root at `0`, preserving `totalDegree` (and `E1Edge`/`IsBHCCPoly`). -/
theorem exists_regularConstantRoot_of_similarity {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (x : Fin 6 → K) (c μ : K) (hc : c ≠ 0) (hμ : μ ≠ 0)
    (hPX : eval (layerProfileLower x) P = 0)
    (hA : eval (layerProfileLower x) (pderiv top4V P) ≠ 0)
    (hsim : ∀ z : Vertex 4 → K,
      eval (fun v ↦ layerProfileUpper x v + c * z v) P =
        μ * eval (fun v ↦ layerProfileLower x v + z v) P) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      Q = AffineCubeConjugacy.substitute (fun v ↦ c ^ weight v) (layerProfileLower x) P ∧
      AllDegCandidate Q ∧
      eval 0 Q = 0 ∧
      eval 0 (pderiv top4V Q) ≠ 0 ∧
      Q.totalDegree = P.totalDegree := by
  let scale4 : Vertex 4 → K := fun v ↦ c ^ weight v
  let shift4 : Vertex 4 → K := layerProfileLower x
  have hscale4 : ∀ v, scale4 v ≠ 0 := fun v ↦ pow_ne_zero _ hc
  let Q := AffineCubeConjugacy.substitute scale4 shift4 P
  let scale5 : Vertex 5 → K := fun w ↦ c ^ weight w
  let shift5 : Vertex 5 → K := fun w ↦
    x ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩
  let unit : Fin 5 → Bool → K := fun _ b ↦ if b then μ else 1
  have hscale5 : ∀ w, scale5 w ≠ 0 := fun w ↦ pow_ne_zero _ hc
  have hunit : ∀ i b, unit i b ≠ 0 := fun _ b ↦ by cases b <;> simp [unit, hμ]
  have hface : ∀ (i : Fin 5) (b : Bool) (f : Vertex 4 → K),
      polyFn P (fun v ↦ scale5 (Fin.insertNth i b v) * f v + shift5 (Fin.insertNth i b v)) =
        unit i b * polyFn Q f := by
    intro i b f
    cases b
    · have hw : ∀ v : Vertex 4, weight (Fin.insertNth i false v) = weight v := fun v ↦ by
        simp [Cube.CountingCompletion.weight_insertNth]
      have harg : (fun v ↦ scale5 (Fin.insertNth i false v) * f v + shift5 (Fin.insertNth i false v)) =
          (fun v ↦ scale4 v * f v + shift4 v) := by
        funext v; simp only [scale5, shift5, scale4, shift4, layerProfileLower, hw]
      simp [unit, harg, Q, polyFn, AffineCubeConjugacy.eval_substitute]
    · have hw : ∀ v : Vertex 4, weight (Fin.insertNth i true v) = weight v + 1 := fun v ↦ by
        simp [Cube.CountingCompletion.weight_insertNth, add_comm]
      have harg1 : (fun v ↦ scale5 (Fin.insertNth i true v) * f v + shift5 (Fin.insertNth i true v)) =
          (fun v ↦ layerProfileUpper x v + c * (scale4 v * f v)) := by
        funext v; simp only [scale5, shift5, scale4, layerProfileUpper, hw, pow_succ]; ring
      have harg2 : (fun v ↦ layerProfileLower x v + scale4 v * f v) =
          (fun v ↦ scale4 v * f v + shift4 v) := by
        funext v; simp only [shift4]; ring
      simp only [unit, ↓reduceIte, harg1, Q, polyFn, AffineCubeConjugacy.eval_substitute]
      rw [hsim (fun v ↦ scale4 v * f v), harg2]
  refine ⟨Q, rfl,
    allDegCandidate_of_face_affine h scale4 shift4 hscale4 scale5 shift5 unit hscale5 hunit hface,
    ?_, ?_, totalDegree_substitute_eq_allDeg scale4 shift4 hscale4 P⟩
  · simp only [Q, AffineCubeConjugacy.eval_substitute, Pi.zero_apply, mul_zero, zero_add]
    exact hPX
  · rw [pderiv_substitute_allDeg scale4 shift4 P top4V]
    simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply, mul_zero, zero_add]
    exact mul_ne_zero (hscale4 top4V) hA

/-- Common translation `X_v ↦ X_v + t` preserves `AllDegCandidate`, `totalDegree`, `E1Edge`,
and `IsBHCCPoly`, moving any regular constant root `t` to `0`. -/
theorem exists_zeroRegularConstantRoot_of_hasRegularConstantRoot [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hroot : HasRegularConstantRoot P) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧ eval 0 Q = 0 ∧ eval 0 (pderiv top4V Q) ≠ 0 ∧ Q.totalDegree = P.totalDegree := by
  obtain ⟨t, ht0, htA⟩ := hroot
  let scale4 : Vertex 4 → K := fun _ ↦ 1
  let shift4 : Vertex 4 → K := fun _ ↦ t
  let Q := AffineCubeConjugacy.substitute scale4 shift4 P
  have hQbhcc : IsBHCCPoly Q :=
    isBHCCPoly_of_face_affine h scale4 shift4 (fun _ ↦ one_ne_zero)
      (fun _ ↦ 1) (fun _ ↦ t) (fun _ _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      (fun _ _ f ↦ by simp [scale4, shift4, polyFn, AffineCubeConjugacy.eval_substitute])
  refine ⟨Q, hQbhcc, ?_, ?_, totalDegree_substitute_eq_allDeg scale4 shift4 (fun _ ↦ one_ne_zero) P⟩
  · simp only [Q, scale4, shift4, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add]
    exact ht0
  · rw [pderiv_substitute_allDeg scale4 shift4 P top4V]
    simp only [scale4, shift4, map_mul, eval_C, one_mul, AffineCubeConjugacy.eval_substitute,
      Pi.zero_apply, mul_zero, zero_add]
    exact htA

/-- Equivalence of `RegConstRootExclusionHyp K` and `ZeroRegConstRootExclusionHyp K`. -/
theorem regConstRootExclusionHyp_iff_zero [IsAlgClosed K] [CharZero K] :
    RegConstRootExclusionHyp K ↔ ZeroRegConstRootExclusionHyp K := by
  constructor
  · intro h P hbhcc h0 hA
    exact h P hbhcc ⟨0, h0, hA⟩
  · intro h P hbhcc hroot
    obtain ⟨Q, hQ, hQ0, hQA, _⟩ :=
      exists_zeroRegularConstantRoot_of_hasRegularConstantRoot hbhcc hroot
    exact h Q hQ hQ0 hQA

end AllDegConjugacy

end IntegrableSystems.BHCC.GlobalO1
