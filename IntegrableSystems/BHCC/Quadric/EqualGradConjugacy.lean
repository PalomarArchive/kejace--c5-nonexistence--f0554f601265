module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.AffineCubeConjugacy

/-!
# Equal-gradient layered conjugacy (`CONJ`)

Given an irreducible, full-support, consistent multiaffine quadric `P` over any field `K`
that admits a regular consecutive Hamming-layer pair `(X, Y)` with proportional gradients
`P_T(Y) * P_v(X) = P_T(X) * P_v(Y)` for all `v` (zero non-top gradient entries allowed),
the invertible coordinate-wise affine change
`u_v = X_v + c^{|v|} y_v` (with `c = P_T(Y) / P_T(X) ≠ 0`) produces a polynomial `Q` that is
again a `QuadricCandidate`, has a regular constant root at `0`, and satisfies
`IsAffine Q → IsAffine P`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section EqualGradConjugacy

variable {K : Type*} [Field K]

/-! ### Coordinate-wise affine substitution algebra -/

private theorem substitute_eq_aeval {σ : Type*} (scale shift : σ → K) (P : MvPolynomial σ K) :
    AffineCubeConjugacy.substitute scale shift P =
      aeval (fun v ↦ C (scale v) * X v + C (shift v)) P := by
  rfl

/-- Coordinate-wise invertible affine substitution as a `K`-algebra automorphism. -/
noncomputable def affineSubstEquiv {σ : Type*} (scale shift : σ → K)
    (hscale : ∀ v, scale v ≠ 0) :
    MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom
    (aeval (fun v ↦ C (scale v) * X v + C (shift v)))
    (aeval (fun v ↦ C (scale v)⁻¹ * X v + C (-(scale v)⁻¹ * shift v)))
    (by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, map_mul, aeval_C,
        algebraMap_eq]
      have hs := hscale v
      have h1 : (C (scale v)⁻¹ : MvPolynomial σ K) * C (scale v) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hs, map_one]
      have h2 : (C (scale v)⁻¹ : MvPolynomial σ K) * C (shift v) +
          C (-(scale v)⁻¹) * C (shift v) = 0 := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : (scale v)⁻¹ * shift v + -(scale v)⁻¹ * shift v = 0 := by ring
        rw [this, map_zero]
      linear_combination X v * h1 + h2)
    (by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, map_mul, aeval_C,
        algebraMap_eq]
      have hs := hscale v
      have h1 : (C (scale v) : MvPolynomial σ K) * C (scale v)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hs, map_one]
      have h2 : (C (scale v) : MvPolynomial σ K) * C (-(scale v)⁻¹) * C (shift v) +
          C (shift v) = 0 := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : scale v * -(scale v)⁻¹ * shift v + shift v = 0 := by
          field_simp; ring
        rw [this, map_zero]
      linear_combination X v * h1 + h2)

private theorem affineSubstEquiv_apply {σ : Type*} (scale shift : σ → K)
    (hscale : ∀ v, scale v ≠ 0) (P : MvPolynomial σ K) :
    affineSubstEquiv scale shift hscale P = AffineCubeConjugacy.substitute scale shift P := rfl

private theorem pderiv_substitute {σ : Type*} [DecidableEq σ] (scale shift : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    pderiv v (AffineCubeConjugacy.substitute scale shift P) =
      C (scale v) * AffineCubeConjugacy.substitute scale shift (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [substitute_eq_aeval]
  | add p q hp hq =>
    simp only [substitute_eq_aeval, map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | mul_X p w ih =>
    simp only [substitute_eq_aeval, map_mul, aeval_X, Derivation.leibniz, pderiv_X,
      map_add, pderiv_C, add_zero, smul_eq_mul] at ih ⊢
    rw [ih]
    by_cases hvw : w = v
    · subst hvw
      simp only [Pi.single_eq_same, mul_one, map_one]
      ring
    · simp only [Pi.single_eq_of_ne hvw, mul_zero, add_zero, map_zero]
      ring

private theorem degreeOf_linear_le {σ : Type*} [DecidableEq σ] (a b : K) (w v : σ) :
    (C a * X w + C b : MvPolynomial σ K).degreeOf v ≤ if w = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, degreeOf_X]
  by_cases h : w = v
  · simp [h]
  · simp [h, Ne.symm h]

private theorem degreeOf_pow_le {σ : Type*} (v : σ) (p : MvPolynomial σ K) (n : ℕ) :
    (p ^ n).degreeOf v ≤ n * p.degreeOf v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (degreeOf_mul_le v (p ^ n) p).trans ?_
    have : (n + 1) * p.degreeOf v = n * p.degreeOf v + p.degreeOf v := by ring
    omega

private theorem degreeOf_prod_le {ι σ : Type*} (v : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).degreeOf v ≤ ∑ i ∈ s, (f i).degreeOf v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add_left ih _)

private theorem degreeOf_sum_le {ι σ : Type*} (v : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) (n : ℕ) (h : ∀ i ∈ s, (f i).degreeOf v ≤ n) :
    (∑ i ∈ s, f i).degreeOf v ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degreeOf_add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem degreeOf_substitute_le {σ : Type*} [DecidableEq σ] (scale shift : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    (AffineCubeConjugacy.substitute scale shift P).degreeOf v ≤ P.degreeOf v := by
  classical
  conv_lhs => rw [substitute_eq_aeval, P.as_sum, map_sum]
  refine degreeOf_sum_le (K := K) v P.support _ (P.degreeOf v) fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v m.support _).trans ?_
  have hterm : ∀ w ∈ m.support,
      ((C (scale w) * X w + C (shift w)) ^ m w).degreeOf v ≤ if w = v then m w else 0 := by
    intro w _
    refine (degreeOf_pow_le v _ (m w)).trans ?_
    have hlin := degreeOf_linear_le (scale w) (shift w) w v
    by_cases hwv : w = v
    · simp only [hwv, ↓reduceIte] at hlin ⊢
      have := Nat.mul_le_mul_left (m v) hlin
      simpa using this
    · simp only [hwv, ↓reduceIte] at hlin ⊢
      have := Nat.mul_le_mul_left (m w) hlin
      simpa using this
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum : ∑ w ∈ m.support, (if w = v then m w else 0) = m v := by
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hv).symm
  rw [hsum]
  exact monomial_le_degreeOf v hm

private theorem degreeOf_substitute_eq {σ : Type*} [DecidableEq σ] (scale shift : σ → K)
    (hscale : ∀ w, scale w ≠ 0) (P : MvPolynomial σ K) (v : σ) :
    (AffineCubeConjugacy.substitute scale shift P).degreeOf v = P.degreeOf v := by
  apply le_antisymm (degreeOf_substitute_le scale shift P v)
  have hinv := (affineSubstEquiv scale shift hscale).symm_apply_apply P
  have hle := degreeOf_substitute_le (fun w ↦ (scale w)⁻¹) (fun w ↦ -(scale w)⁻¹ * shift w)
    (AffineCubeConjugacy.substitute scale shift P) v
  change (affineSubstEquiv scale shift hscale).symm
    (affineSubstEquiv scale shift hscale P) = P at hinv
  change ((affineSubstEquiv scale shift hscale).symm
    (affineSubstEquiv scale shift hscale P)).degreeOf v ≤ _ at hle
  rwa [hinv] at hle

private theorem totalDegree_linear_le {σ : Type*} (a b : K) (w : σ) :
    (C a * X w + C b : MvPolynomial σ K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

private theorem totalDegree_pow_le {σ : Type*} (p : MvPolynomial σ K) (n : ℕ) :
    (p ^ n).totalDegree ≤ n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (totalDegree_mul (p ^ n) p).trans ?_
    have : (n + 1) * p.totalDegree = n * p.totalDegree + p.totalDegree := by ring
    omega

private theorem totalDegree_prod_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (n : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_substitute_le {σ : Type*} (scale shift : σ → K)
    (P : MvPolynomial σ K) :
    (AffineCubeConjugacy.substitute scale shift P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [substitute_eq_aeval, P.as_sum, map_sum]
  refine totalDegree_sum_le (K := K) P.support _ P.totalDegree fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_prod_le m.support _).trans ?_
  have hterm : ∀ w ∈ m.support, ((C (scale w) * X w + C (shift w)) ^ m w).totalDegree ≤ m w := by
    intro w _
    refine (totalDegree_pow_le _ (m w)).trans ?_
    have := Nat.mul_le_mul_left (m w) (totalDegree_linear_le (scale w) (shift w) w)
    simpa using this
  exact (Finset.sum_le_sum hterm).trans (le_totalDegree hm)

private theorem totalDegree_substitute_eq {σ : Type*} (scale shift : σ → K)
    (hscale : ∀ w, scale w ≠ 0) (P : MvPolynomial σ K) :
    (AffineCubeConjugacy.substitute scale shift P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_substitute_le scale shift P)
  have hinv := (affineSubstEquiv scale shift hscale).symm_apply_apply P
  have hle := totalDegree_substitute_le (fun w ↦ (scale w)⁻¹) (fun w ↦ -(scale w)⁻¹ * shift w)
    (AffineCubeConjugacy.substitute scale shift P)
  change (affineSubstEquiv scale shift hscale).symm
    (affineSubstEquiv scale shift hscale P) = P at hinv
  change ((affineSubstEquiv scale shift hscale).symm
    (affineSubstEquiv scale shift hscale P)).totalDegree ≤ _ at hle
  rwa [hinv] at hle

/-! ### Exact two-point Taylor identity for multiaffine quadrics (every characteristic) -/

/-- The homogeneous quadratic part of `P` evaluated at `z`:
`P(z) - P(0) - ∑_v (∂_v P)(0) z_v`. -/
private noncomputable def quadPart (P : MvPolynomial (Vertex 4) K) (z : Vertex 4 → K) : K :=
  eval z P - eval 0 P - ∑ v : Vertex 4, eval 0 (pderiv v P) * z v

private theorem quadPart_zero (z : Vertex 4 → K) : quadPart (0 : MvPolynomial (Vertex 4) K) z = 0 := by
  simp [quadPart]

private theorem quadPart_add (p q : MvPolynomial (Vertex 4) K) (z : Vertex 4 → K) :
    quadPart (p + q) z = quadPart p z + quadPart q z := by
  simp only [quadPart, map_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem quadPart_C_mul (c : K) (p : MvPolynomial (Vertex 4) K) (z : Vertex 4 → K) :
    quadPart (C c * p) z = c * quadPart p z := by
  simp only [quadPart, map_mul, eval_C, pderiv_C_mul, mul_assoc, ← Finset.mul_sum]
  ring

private theorem eval_add_eq_taylor_of_isQuadric {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (f z : Vertex 4 → K) :
    eval (fun v ↦ f v + z v) P =
      eval f P + (∑ v : Vertex 4, eval f (pderiv v P) * z v) + quadPart P z := by
  refine quadric_linear_ind h (fun Q ↦
      eval (fun v ↦ f v + z v) Q =
        eval f Q + (∑ v : Vertex 4, eval f (pderiv v Q) * z v) + quadPart Q z)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [quadPart_zero]
  · intro p q hp hq
    simp only [map_add, add_mul, Finset.sum_add_distrib, quadPart_add] at hp hq ⊢
    rw [hp, hq]; ring
  · intro c p hp
    simp only [map_mul, eval_C, pderiv_C_mul, mul_assoc, ← Finset.mul_sum, quadPart_C_mul] at hp ⊢
    rw [hp]; ring
  · simp [quadPart]
  · intro w
    have hsum (Y : Vertex 4 → K) :
        ∑ v : Vertex 4, eval Y (pderiv v (X w : MvPolynomial (Vertex 4) K)) * z v = z w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw
        simp [Pi.single_eq_of_ne (Ne.symm hvw)]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [quadPart, eval_X, eval_X, eval_X, eval_X, hsum, hsum]
    simp only [Pi.zero_apply]
    ring
  · intro u v huv
    have hp (w : Vertex 4) (Y : Vertex 4 → K) :
        eval Y (pderiv w (X u * X v : MvPolynomial (Vertex 4) K)) =
          (if w = u then Y v else 0) + (if w = v then Y u else 0) := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
      by_cases hwu : w = u <;> by_cases hwv : w = v
      · exact absurd (hwu.symm.trans hwv) huv
      · subst hwu; simp [hwv]
      · subst hwv; simp [hwu]
      · simp [hwu, hwv]
    have hsum (Y : Vertex 4 → K) :
        ∑ w : Vertex 4, eval Y (pderiv w (X u * X v : MvPolynomial (Vertex 4) K)) * z w =
          Y v * z u + Y u * z v := by
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [quadPart, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X,
      eval_X, eval_X, eval_X, eval_X, hsum, hsum]
    simp only [Pi.zero_apply]
    ring

private theorem quadPart_smul_of_isQuadric {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (c : K) (z : Vertex 4 → K) :
    quadPart P (fun v ↦ c * z v) = c ^ 2 * quadPart P z := by
  refine quadric_linear_ind h (fun Q ↦ quadPart Q (fun v ↦ c * z v) = c ^ 2 * quadPart Q z)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [quadPart_zero]
  · intro p q hp hq
    rw [quadPart_add, quadPart_add, hp, hq]; ring
  · intro s p hp
    rw [quadPart_C_mul, quadPart_C_mul, hp]; ring
  · simp [quadPart]
  · intro w
    have hsum (y : Vertex 4 → K) :
        ∑ v : Vertex 4, eval 0 (pderiv v (X w : MvPolynomial (Vertex 4) K)) * y v = y w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw
        simp [Pi.single_eq_of_ne (Ne.symm hvw)]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [quadPart, quadPart, eval_X, eval_X, eval_X, hsum, hsum]
    simp only [Pi.zero_apply]
    ring
  · intro u v huv
    have h0 (w : Vertex 4) :
        eval 0 (pderiv w (X u * X v : MvPolynomial (Vertex 4) K)) = 0 := by
      simp [Derivation.leibniz, pderiv_X]
    simp only [quadPart, map_mul, eval_X, Pi.zero_apply, h0, zero_mul, Finset.sum_const_zero,
      mul_zero, sub_zero]
    ring

/-- Exact two-point polynomial identity for a multiaffine quadric with roots `X, Y` and
proportional gradients `(∂_v P)(Y) = c * (∂_v P)(X)`:
`P(Y + c z) = c² P(X + z)` in every characteristic. -/
private theorem eval_two_point_quadric {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    {X Y : Vertex 4 → K} {c : K}
    (hX : eval X P = 0) (hY : eval Y P = 0)
    (hgrad : ∀ v : Vertex 4, eval Y (pderiv v P) = c * eval X (pderiv v P))
    (z : Vertex 4 → K) :
    eval (fun v ↦ Y v + c * z v) P = c ^ 2 * eval (fun v ↦ X v + z v) P := by
  rw [eval_add_eq_taylor_of_isQuadric h Y (fun v ↦ c * z v),
    eval_add_eq_taylor_of_isQuadric h X z, quadPart_smul_of_isQuadric h c z, hX, hY]
  have hsum : ∑ v : Vertex 4, eval Y (pderiv v P) * (c * z v) =
      c ^ 2 * ∑ v : Vertex 4, eval X (pderiv v P) * z v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hgrad v]; ring
  rw [hsum]
  ring

/-! ### Main conjugacy theorem (`CONJ`) -/

/-- Equal-gradient layered conjugacy (`CONJ`): an irreducible, full-support, consistent
multiaffine quadric admitting a regular proportional-gradient layered pair is affinely
conjugate to a `QuadricCandidate` with a regular constant root at `0`, preserving affineness. -/
theorem exists_regularConstantRoot_conjugate {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hpair : HasRegularPropGradPair P) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      QuadricCandidate Q ∧ HasRegularConstantRoot Q ∧ (IsAffine Q → IsAffine P) := by
  obtain ⟨x, hPX, hPY, hA, hB, hgrad⟩ := hpair
  set A : K := eval (layerProfileLower x) (pderiv top4V P) with hAdef
  set B : K := eval (layerProfileUpper x) (pderiv top4V P) with hBdef
  set c : K := B / A with hcdef
  have hc : c ≠ 0 := div_ne_zero hB hA
  have hgrad' : ∀ v : Vertex 4,
      eval (layerProfileUpper x) (pderiv v P) = c * eval (layerProfileLower x) (pderiv v P) := by
    intro v
    have hv := hgrad v
    rw [hcdef]
    field_simp [hA]
    linear_combination -hv
  let scale4 : Vertex 4 → K := fun v ↦ c ^ (weight v)
  let shift4 : Vertex 4 → K := layerProfileLower x
  have hscale4 : ∀ v : Vertex 4, scale4 v ≠ 0 := fun v ↦ pow_ne_zero _ hc
  let Q : MvPolynomial (Vertex 4) K := AffineCubeConjugacy.substitute scale4 shift4 P
  let scale5 : Vertex 5 → K := fun w ↦ c ^ (weight w)
  let shift5 : Vertex 5 → K := fun w ↦
    x ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩
  let unit : Fin 5 → Bool → K := fun _ b ↦ if b then c ^ 2 else 1
  have hscale5 : ∀ w : Vertex 5, scale5 w ≠ 0 := fun w ↦ pow_ne_zero _ hc
  have hunit : ∀ (i : Fin 5) (b : Bool), unit i b ≠ 0 := fun _ b ↦ by
    cases b
    · simp [unit]
    · simp [unit, pow_ne_zero 2 hc]
  have hface : ∀ (i : Fin 5) (b : Bool) (f : Vertex 4 → K),
      polyFn P (fun v ↦ scale5 (Fin.insertNth i b v) * f v + shift5 (Fin.insertNth i b v)) =
        unit i b * polyFn Q f := by
    intro i b f
    cases b
    · have hw : ∀ v : Vertex 4, weight (Fin.insertNth i false v) = weight v := fun v ↦ by
        simp [Cube.CountingCompletion.weight_insertNth]
      have harg : (fun v ↦ scale5 (Fin.insertNth i false v) * f v + shift5 (Fin.insertNth i false v)) =
          (fun v ↦ scale4 v * f v + shift4 v) := by
        funext v
        simp only [scale5, shift5, scale4, shift4, layerProfileLower, hw]
      simp [unit, harg, Q, polyFn, AffineCubeConjugacy.eval_substitute]
    · have hw : ∀ v : Vertex 4, weight (Fin.insertNth i true v) = weight v + 1 := fun v ↦ by
        simp [Cube.CountingCompletion.weight_insertNth, add_comm]
      have harg1 : (fun v ↦ scale5 (Fin.insertNth i true v) * f v + shift5 (Fin.insertNth i true v)) =
          (fun v ↦ layerProfileUpper x v + c * (scale4 v * f v)) := by
        funext v
        simp only [scale5, shift5, scale4, layerProfileUpper, hw, pow_succ]
        ring
      have harg2 : (fun v ↦ layerProfileLower x v + scale4 v * f v) =
          (fun v ↦ scale4 v * f v + shift4 v) := by
        funext v; simp only [shift4]; ring
      simp only [unit, ↓reduceIte, harg1, Q, polyFn, AffineCubeConjugacy.eval_substitute]
      rw [eval_two_point_quadric h.isQuadric hPX hPY hgrad' (fun v ↦ scale4 v * f v), harg2]
  refine ⟨Q, ?_, ?_, ?_⟩
  · refine
      { irreducible := h.irreducible.map (affineSubstEquiv scale4 shift4 hscale4).toMulEquiv
        fullSupport := fun v ↦ by
          rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_substitute_eq scale4 shift4 hscale4]
          exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport v)
        multiAffine := fun v ↦ by
          rw [degreeOf_substitute_eq scale4 shift4 hscale4]
          exact h.multiAffine v
        degLeTwo := by
          rw [totalDegree_substitute_eq scale4 shift4 hscale4]
          exact h.degLeTwo
        consistent := AffineCubeConjugacy.consistent5_of_face_affine
          scale5 shift5 unit hscale5 hunit hface h.consistent }
  · refine ⟨0, ?_, ?_⟩
    · simp only [Q, polyFn, AffineCubeConjugacy.eval_substitute, mul_zero, zero_add]
      exact hPX
    · rw [show pderiv top4V Q = C (scale4 top4V) *
          AffineCubeConjugacy.substitute scale4 shift4 (pderiv top4V P) from
        pderiv_substitute scale4 shift4 P top4V]
      simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, mul_zero, zero_add]
      exact mul_ne_zero (hscale4 top4V) hA
  · intro hQaff
    unfold IsAffine at hQaff ⊢
    rwa [totalDegree_substitute_eq scale4 shift4 hscale4] at hQaff

end EqualGradConjugacy

end IntegrableSystems.BHCC.Quadric
