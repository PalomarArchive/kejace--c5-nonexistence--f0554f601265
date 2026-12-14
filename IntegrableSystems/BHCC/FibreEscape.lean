module

public import IntegrableSystems.BHCC.EdgeControl

/-!
# E1-edge by fibre escape: a general criterion

Archon-original (iter 920, Step 2 Track A, S2-A3 FE-1/FE-2; blueprint chapter
`BHCC_FibreEscape`). The argument of `e1Edge_qstar` is turned into criteria that any candidate
equation can use:

* `e1Edge_of_finiteEdgeSections` (FE-1, over an algebraically closed field): if every generic
  open of every solution locus contains two solutions with a common `i`-edge pair whose common
  edge sections form a finite set, then `E1Edge Q`;
* `finite_common_zeros` (FE-2, any field): two non-proportional bilinear forms `c₀xy + c₁x + c₂y
  + c₃`, the first nondegenerate, have finitely many common zeros; with the Möbius transport
  `bilMob` of coefficient vectors;
* `e1Edge_of_bilinearEscape` (over an algebraically closed field): an edge-bilinear `Q` with the
  bilinear escape property satisfies `E1Edge Q` (over any field it has finite edge sections,
  `finiteEdgeSections_of_bilinearEscape`);
* `edgeBilinear_eval`: a polynomial of degree at most one in the two edge variables is
  edge-bilinear with coefficients `edgeCoeffs`.

Scope: these are criteria. They prove `E1Edge` for no new equation, prove no `Consistent5`, and
are not BHCC results. The E1 scope is the full specification (arbitrary relation `R`, arbitrary
rational potentials `φ_w`); bilinearity is a hypothesis on `Q` only. `Spec` is not modified.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

/-! ## Edge replacement -/

section Replace

variable {K : Type*}

/-- The values `(f(ℓ_w), f(ħ_w))` of `f` at the two ends of the `i`-edge `e_w`. -/
def edgePair (i : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) : Fin 2 → K :=
  ![f (Fin.insertNth i false w), f (Fin.insertNth i true w)]

/-- `f` with its values at the two ends of the `i`-edge `e_w` replaced by `p 0`, `p 1`. -/
def replaceEdge (i : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) (p : Fin 2 → K) : Vertex 4 → K :=
  Function.update (Function.update f (Fin.insertNth i false w) (p 0)) (Fin.insertNth i true w)
    (p 1)

/-- Replacing an edge pair by itself does nothing. -/
theorem replaceEdge_self (i : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) :
    replaceEdge i w f (edgePair i w f) = f := by
  simp [replaceEdge, edgePair]

/-- The edge pair of `replaceEdge i w f p` is `p`. -/
theorem edgePair_replaceEdge (i : Fin 4) (w : Vertex 3) (f : Vertex 4 → K) (p : Fin 2 → K) :
    edgePair i w (replaceEdge i w f p) = p := by
  funext k
  fin_cases k <;> simp [replaceEdge, edgePair]

/-- Replacing the edge pair at `w` leaves the edge pairs at every `w' ≠ w` unchanged. -/
theorem replaceEdge_other (i : Fin 4) {w w' : Vertex 3} (hw : w' ≠ w) (f : Vertex 4 → K)
    (p : Fin 2 → K) : edgePair i w' (replaceEdge i w f p) = edgePair i w' f := by
  have h1 : ∀ ε ε', (Fin.insertNth i ε w' : Vertex 4) ≠ Fin.insertNth i ε' w := by
    intro ε ε' h
    apply hw
    simpa using congrArg (Fin.removeNth i) h
  funext k
  fin_cases k <;> simp [replaceEdge, edgePair, h1]

end Replace

/-! ## Restriction of a polynomial to an edge -/

section Restrict

variable {K : Type*} [Field K]

/-- The restriction `h_f ∈ K[x, y]` of `h` to the `i`-edge `e_w` through `f`: substitute `X 0` at
`ℓ_w`, `X 1` at `ħ_w` and the constant `f v` elsewhere (the `restrict2` of `EdgeControl`, which is
private there, specialised to an edge). -/
noncomputable def edgeRestrict (i : Fin 4) (w : Vertex 3) (f : Vertex 4 → K)
    (h : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 2) K :=
  aeval (fun v ↦ if v = Fin.insertNth i true w then X 1
    else if v = Fin.insertNth i false w then X 0 else C (f v)) h

/-- `h_f(p) = h(replaceEdge i w f p)`. -/
theorem eval_edgeRestrict (i : Fin 4) (w : Vertex 3) (f : Vertex 4 → K)
    (h : MvPolynomial (Vertex 4) K) (p : Fin 2 → K) :
    eval p (edgeRestrict i w f h) = eval (replaceEdge i w f p) h := by
  unfold edgeRestrict
  rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
  refine congrArg (fun x ↦ eval x h) (funext fun v ↦ ?_)
  by_cases h2 : v = Fin.insertNth i true w
  · subst h2
    simp [replaceEdge]
  by_cases h1 : v = Fin.insertNth i false w
  · subst h1
    simp [replaceEdge, h2]
  · simp [replaceEdge, h1, h2]

end Restrict

/-! ## The finite-sections criterion (FE-1) -/

section FiniteSections

variable {K : Type*} [Field K]

/-- Finite edge sections: for every direction `i`, gauge `γ`, component `b` and every `h` whose
open set is generic in the solution locus `Z = SolLocus Q γ b`, there are `w` and two solutions
`f, g ∈ Z` with `h ≠ 0` and a common `i`-edge pair at `w`, such that the points `p` with both
`replaceEdge i w f p ∈ Z` and `replaceEdge i w g p ∈ Z` form a finite set. Every generic open must
contain such a pair. -/
def FiniteEdgeSections (Q : (Vertex 4 → K) → K) : Prop :=
  ∀ (i : Fin 4) (γ : MobPair K) (b : Bool) (h : MvPolynomial (Vertex 4) K),
    GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b) →
      ∃ w : Vertex 3, ∃ f ∈ SolLocus Q γ b, eval f h ≠ 0 ∧ ∃ g ∈ SolLocus Q γ b, eval g h ≠ 0 ∧
        edgePair i w f = edgePair i w g ∧ ∃ S : Finset (Fin 2 → K), ∀ p : Fin 2 → K,
          replaceEdge i w f p ∈ SolLocus Q γ b → replaceEdge i w g p ∈ SolLocus Q γ b → p ∈ S

omit [Field K] in
private theorem fin2_eta (q : Fin 2 → K) : ![q 0, q 1] = q := by
  funext k
  fin_cases k <;> rfl

/-- The potential `φ_w` at `f` read through the edge pair. -/
private theorem potential_eq (φ : RatFun2 K) (i : Fin 4) (w : Vertex 3) (u : Vertex 4 → K) :
    φ.eval (u (Fin.insertNth i false w)) (u (Fin.insertNth i true w)) =
      φ.eval (edgePair i w u 0) (edgePair i w u 1) :=
  rfl

/-- FE-1: over an algebraically closed field, finite edge sections imply E1-edge. A criterion: it
proves `E1Edge` for no particular equation and is not a BHCC result. -/
theorem e1Edge_of_finiteEdgeSections [IsAlgClosed K] {Q : (Vertex 4 → K) → K}
    (hQ : FiniteEdgeSections Q) : E1Edge Q := by
  intro i γ b φ R h hL
  obtain ⟨w, f, hfZ, hfh, g, hgZ, hgh, hfg, S, hS⟩ := hQ i γ b h hL.1
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = edgePair i w f := ⟨_, rfl⟩
  have hD₀ : eval p₀ (φ w).den ≠ 0 := by
    rw [hp₀]
    exact (hL.2 f hfh).2.1 w
  have hP₀ : eval p₀ ((φ w).num * C (eval p₀ (φ w).den) - C (eval p₀ (φ w).num) * (φ w).den) =
      0 := by
    simp only [map_sub, map_mul, eval_C]
    ring
  have hG₀ : eval p₀ ((φ w).den * edgeRestrict i w f h * edgeRestrict i w g h) ≠ 0 := by
    have e1 : eval (replaceEdge i w f p₀) h = eval f h := by rw [hp₀, replaceEdge_self]
    have e2 : eval (replaceEdge i w g p₀) h = eval g h := by rw [hp₀, hfg, replaceEdge_self]
    rw [map_mul, map_mul, eval_edgeRestrict, eval_edgeRestrict, e1, e2]
    exact mul_ne_zero (mul_ne_zero hD₀ hfh) hgh
  obtain ⟨p, hpS, hpP, hpG⟩ := exists_notMem_of_curve S hP₀ hG₀
  rw [map_mul, map_mul, eval_edgeRestrict, eval_edgeRestrict] at hpG
  have hDp := left_ne_zero_of_mul (left_ne_zero_of_mul hpG)
  have hfp := right_ne_zero_of_mul (left_ne_zero_of_mul hpG)
  have hgp := right_ne_zero_of_mul hpG
  have hφ : (φ w).eval (p 0) (p 1) = (φ w).eval (p₀ 0) (p₀ 1) := by
    unfold RatFun2.eval
    rw [fin2_eta p, fin2_eta p₀, div_eq_div_iff hDp hD₀]
    simp only [map_sub, map_mul, eval_C] at hpP
    linear_combination hpP
  have key : ∀ u, eval u h ≠ 0 → u ∈ SolLocus Q γ b → edgePair i w u = p₀ →
      eval (replaceEdge i w u p) h ≠ 0 → replaceEdge i w u p ∈ SolLocus Q γ b := by
    intro u hu huZ hup hu'
    refine (hL.saturated hu' hu fun w' ↦ ?_).mpr huZ
    rw [potential_eq, potential_eq (u := u)]
    by_cases hw : w' = w
    · subst hw
      rw [edgePair_replaceEdge, hup, hφ]
    · rw [replaceEdge_other i hw]
  exact hpS (hS p (key f hfh hfZ hp₀.symm hfp) (key g hgh hgZ (hfg ▸ hp₀.symm) hgp))

end FiniteSections

/-! ## Project-local Mathlib supplement — bilinear sections (FE-2) -/

section Bilinear

variable {K : Type*} [Field K]

/-- The bilinear form `c₀xy + c₁x + c₂y + c₃ = (x, 1) C (y, 1)ᵀ` with `C = [[c₀, c₁], [c₂, c₃]]`. -/
def bil (c : Fin 4 → K) (x y : K) : K := c 0 * x * y + c 1 * x + c 2 * y + c 3

/-- The determinant `c₀c₃ - c₁c₂` of the coefficient matrix of `bil c`. -/
def bilDet (c : Fin 4 → K) : K := c 0 * c 3 - c 1 * c 2

/-- Step 3 of FE-2: vanishing eliminant coefficients force proportionality. -/
private theorem eq_smul_of_coeffs {c c' : Fin 4 → K} (hc : bilDet c ≠ 0)
    (h2 : c 0 * c' 1 - c 1 * c' 0 = 0)
    (h1 : c 2 * c' 1 + c 0 * c' 3 - c 3 * c' 0 - c 1 * c' 2 = 0)
    (h0 : c 2 * c' 3 - c 3 * c' 2 = 0) : ∃ l : K, c' = l • c := by
  unfold bilDet at hc
  obtain ⟨l, hl0, hl1⟩ : ∃ l : K, c' 0 = l * c 0 ∧ c' 1 = l * c 1 := by
    by_cases ha : c 0 = 0
    · have hb : c 1 ≠ 0 := by
        intro hb
        exact hc (by rw [ha, hb]; ring)
      refine ⟨c' 1 / c 1, ?_, by field_simp⟩
      rw [ha] at h2 ⊢
      have : c 1 * c' 0 = 0 := by linear_combination -h2
      rw [mul_zero]
      exact (mul_eq_zero.mp this).resolve_left hb
    · refine ⟨c' 0 / c 0, by field_simp, ?_⟩
      field_simp
      linear_combination h2
  have hv : (c 0 * c 3 - c 1 * c 2) * (c' 3 - l * c 3) = 0 := by
    linear_combination c 3 * (h1 - c 2 * hl1 + c 3 * hl0) - c 1 * h0
  have hu : (c 0 * c 3 - c 1 * c 2) * (c' 2 - l * c 2) = 0 := by
    linear_combination c 2 * (h1 - c 2 * hl1 + c 3 * hl0) - c 0 * h0
  have e3 := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hc)
  have e2 := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hc)
  refine ⟨l, funext fun k ↦ ?_⟩
  fin_cases k <;> simp [hl0, hl1, e2, e3]

/-- The eliminant `r(x) = (c'₁x + c'₃)(c₀x + c₂) - (c₁x + c₃)(c'₀x + c'₂)`, in coefficient form. -/
private noncomputable def elim (c c' : Fin 4 → K) : Polynomial K :=
  Polynomial.C (c 0 * c' 1 - c 1 * c' 0) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 * c' 1 + c 0 * c' 3 - c 3 * c' 0 - c 1 * c' 2) * Polynomial.X +
    Polynomial.C (c 2 * c' 3 - c 3 * c' 2)

private theorem elim_ne_zero {c c' : Fin 4 → K} (hc : bilDet c ≠ 0)
    (hc' : ∀ l : K, c' ≠ l • c) : elim c c' ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) h
  have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
  simp only [elim, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2 h1 h0
  norm_num at h2 h1 h0
  obtain ⟨l, hl⟩ := eq_smul_of_coeffs hc h2 h1 h0
  exact hc' l hl

private theorem eval_elim {c c' : Fin 4 → K} {x y : K} (h : bil c x y = 0)
    (h' : bil c' x y = 0) : (elim c c').eval x = 0 := by
  simp only [elim, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  unfold bil at h h'
  linear_combination (c 0 * x + c 2) * h' - (c' 0 * x + c' 2) * h

/-- FE-2 (any field): if `bil c` is nondegenerate and `c'` is not a multiple of `c`, the common
zero set of `bil c` and `bil c'` in `K²` is finite (it lies over the at most two roots of the
eliminant; project-local). -/
theorem finite_common_zeros {c c' : Fin 4 → K} (hc : bilDet c ≠ 0) (hc' : ∀ l : K, c' ≠ l • c) :
    {p : Fin 2 → K | bil c (p 0) (p 1) = 0 ∧ bil c' (p 0) (p 1) = 0}.Finite := by
  classical
  refine (((elim c c').roots.toFinset.image fun x ↦
    ![x, -(c 1 * x + c 3) / (c 0 * x + c 2)]).finite_toSet).subset ?_
  rintro p ⟨h, h'⟩
  have hden : c 0 * p 0 + c 2 ≠ 0 := by
    intro hz
    apply hc
    unfold bil at h
    unfold bilDet
    have hd : c 1 * p 0 + c 3 = 0 := by linear_combination h - p 1 * hz
    linear_combination c 0 * hd - c 1 * hz
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
  refine ⟨p 0, (Polynomial.mem_roots (elim_ne_zero hc hc')).mpr (eval_elim h h'), ?_⟩
  funext k
  fin_cases k
  · rfl
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_eq_iff hden]
    unfold bil at h
    linear_combination -h

omit [Field K] in
/-- The coefficient matrix `[[c₀, c₁], [c₂, c₃]]`. -/
def _p_BHCC_FibreEscape_bilMat (c : Fin 4 → K) : Matrix (Fin 2) (Fin 2) K := !![c 0, c 1; c 2, c 3]

omit [Field K] in
/-- The coefficient vector of a `2 × 2` matrix. -/
def _p_BHCC_FibreEscape_bilVec (D : Matrix (Fin 2) (Fin 2) K) : Fin 4 → K := ![D 0 0, D 0 1, D 1 0, D 1 1]

omit [Field K] in
private theorem bilVec_bilMat (c : Fin 4 → K) : _p_BHCC_FibreEscape_bilVec (_p_BHCC_FibreEscape_bilMat c) = c := by
  funext k
  fin_cases k <;> rfl

omit [Field K] in
private theorem bilMat_bilVec (D : Matrix (Fin 2) (Fin 2) K) : _p_BHCC_FibreEscape_bilMat (_p_BHCC_FibreEscape_bilVec D) = D := by
  ext j k
  fin_cases j <;> fin_cases k <;> rfl

/-- The Möbius transform of a coefficient vector: the coefficient vector of `Mᵀ C N`. -/
def bilMob (M N : GL (Fin 2) K) (c : Fin 4 → K) : Fin 4 → K :=
  _p_BHCC_FibreEscape_bilVec ((M : Matrix (Fin 2) (Fin 2) K).transpose * _p_BHCC_FibreEscape_bilMat c * (N : Matrix (Fin 2) (Fin 2) K))

/-- Möbius transport of a bilinear section, with the denominators cleared. -/
theorem bil_mob {M N : GL (Fin 2) K} {x y : K} (hx : NonPole M x) (hy : NonPole N y)
    (c : Fin 4 → K) :
    bil c (mob M x) (mob N y) * (M 1 0 * x + M 1 1) * (N 1 0 * y + N 1 1) =
      bil (bilMob M N c) x y := by
  have e1 : (M 1 0 * x + M 1 1) * mob M x = M 0 0 * x + M 0 1 := by
    have hx' : M 1 0 * x + M 1 1 ≠ 0 := hx
    unfold mob
    field_simp
  have e2 : (N 1 0 * y + N 1 1) * mob N y = N 0 0 * y + N 0 1 := by
    have hy' : N 1 0 * y + N 1 1 ≠ 0 := hy
    unfold mob
    field_simp
  simp only [bil, bilMob, _p_BHCC_FibreEscape_bilVec, _p_BHCC_FibreEscape_bilMat, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val]
  linear_combination (c 0 * mob N y * (N 1 0 * y + N 1 1) + c 1 * (N 1 0 * y + N 1 1)) * e1 +
    (c 0 * (M 0 0 * x + M 0 1) + c 2 * (M 1 0 * x + M 1 1)) * e2

/-- `det (Mᵀ C N) = det M · det N · det C`. -/
theorem bilDet_bilMob (M N : GL (Fin 2) K) (c : Fin 4 → K) :
    bilDet (bilMob M N c) =
      (M : Matrix (Fin 2) (Fin 2) K).det * (N : Matrix (Fin 2) (Fin 2) K).det * bilDet c := by
  have h : ∀ D : Matrix (Fin 2) (Fin 2) K, bilDet (_p_BHCC_FibreEscape_bilVec D) = D.det := by
    intro D
    rw [Matrix.det_fin_two]
    rfl
  have h' : bilDet c = (_p_BHCC_FibreEscape_bilMat c).det := by rw [← h, bilVec_bilMat]
  rw [bilMob, h, h', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- `bilMob M N` is linear in the coefficient vector (scalar part). -/
theorem bilMob_smul (M N : GL (Fin 2) K) (l : K) (c : Fin 4 → K) :
    bilMob M N (l • c) = l • bilMob M N c := by
  have : _p_BHCC_FibreEscape_bilMat (l • c) = l • _p_BHCC_FibreEscape_bilMat c := by
    ext j k
    fin_cases j <;> fin_cases k <;> rfl
  rw [bilMob, bilMob, this, Matrix.mul_smul, Matrix.smul_mul]
  funext k
  fin_cases k <;> rfl

/-- `bilMob M N` is injective (`M`, `N` invertible). -/
theorem bilMob_injective (M N : GL (Fin 2) K) : Function.Injective (bilMob M N) := by
  intro c c' h
  have h1 := congrArg _p_BHCC_FibreEscape_bilMat h
  simp only [bilMob, bilMat_bilVec] at h1
  have h2 := congrArg (fun D ↦ ((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).transpose * D *
    ((N⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) h1
  have hM : ((M⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).transpose *
      (M : Matrix (Fin 2) (Fin 2) K).transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have hN : (N : Matrix (Fin 2) (Fin 2) K) * ((N⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [← Matrix.mul_assoc, hM, Matrix.one_mul] at h2
  simp only [Matrix.mul_assoc, hN, Matrix.mul_one] at h2
  rw [← bilVec_bilMat c, ← bilVec_bilMat c', h2]

end Bilinear

/-! ## Edge replacement and the pull-back -/

section Pull

variable {K : Type*} [Field K]

/-- Edge replacement commutes with the pull-back: the new edge values are transformed by the
inverse Möbius maps at the two ends. -/
theorem pull_replaceEdge (γ : MobPair K) (b : Bool) (i : Fin 4) (w : Vertex 3)
    (f : Vertex 4 → K) (p : Fin 2 → K) :
    pull γ b (replaceEdge i w f p) = replaceEdge i w (pull γ b f)
      ![mob (component γ (vertexParity b (Fin.insertNth i false w)))⁻¹ (p 0),
        mob (component γ (vertexParity b (Fin.insertNth i true w)))⁻¹ (p 1)] := by
  have hne : (Fin.insertNth i false w : Vertex 4) ≠ Fin.insertNth i true w := by
    intro h
    simpa using congrFun h i
  funext v
  by_cases h2 : v = Fin.insertNth i true w
  · subst h2
    simp [pull, replaceEdge]
  by_cases h1 : v = Fin.insertNth i false w
  · subst h1
    simp [pull, replaceEdge, hne]
  · simp [pull, replaceEdge, h1, h2]

end Pull

/-! ## The bilinear escape criterion -/

section BilinearEscape

variable {K : Type*} [Field K]

/-- `Q` is bilinear along the `i`-edge `e_w` with coefficient map `c`: `Q` restricted to the edge
through `u` is `bil (c u)`, and `c u` depends only on the fourteen values off the edge. -/
def EdgeBilinear (Q : (Vertex 4 → K) → K) (i : Fin 4) (w : Vertex 3)
    (c : (Vertex 4 → K) → Fin 4 → K) : Prop :=
  (∀ u p, Q (replaceEdge i w u p) = bil (c u) (p 0) (p 1)) ∧
    ∀ u p, c (replaceEdge i w u p) = c u

/-- Bilinear escape along direction `i`: every generic open of every solution locus contains two
solutions with a common `i`-edge pair at some `w` whose (pulled-back) edge sections are
nondegenerate and non-proportional. -/
def BilinearEscape (Q : (Vertex 4 → K) → K) (i : Fin 4)
    (c : Vertex 3 → (Vertex 4 → K) → Fin 4 → K) : Prop :=
  ∀ (γ : MobPair K) (b : Bool) (h : MvPolynomial (Vertex 4) K),
    GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b) →
      ∃ w : Vertex 3, ∃ f ∈ SolLocus Q γ b, eval f h ≠ 0 ∧ ∃ g ∈ SolLocus Q γ b, eval g h ≠ 0 ∧
        edgePair i w f = edgePair i w g ∧ bilDet (c w (pull γ b f)) ≠ 0 ∧
          ∀ l : K, c w (pull γ b g) ≠ l • c w (pull γ b f)

/-- Over any field, edge-bilinearity and bilinear escape in every direction give finite edge
sections (via FE-2 and Möbius transport). -/
theorem finiteEdgeSections_of_bilinearEscape {Q : (Vertex 4 → K) → K}
    (c : Fin 4 → Vertex 3 → (Vertex 4 → K) → Fin 4 → K)
    (hB : ∀ i w, EdgeBilinear Q i w (c i w)) (hE : ∀ i, BilinearEscape Q i (c i)) :
    FiniteEdgeSections Q := by
  intro i γ b h hG
  obtain ⟨w, f, hfZ, hfh, g, hgZ, hgh, hfg, hdet, hprop⟩ := hE i γ b h hG
  have hne : (Fin.insertNth i false w : Vertex 4) ≠ Fin.insertNth i true w := by
    intro h
    simpa using congrFun h i
  obtain ⟨M, hM⟩ : ∃ M, M = (component γ (vertexParity b (Fin.insertNth i false w)))⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (component γ (vertexParity b (Fin.insertNth i true w)))⁻¹ :=
    ⟨_, rfl⟩
  have key : ∀ u p, replaceEdge i w u p ∈ SolLocus Q γ b →
      bil (bilMob M N (c i w (pull γ b u))) (p 0) (p 1) = 0 := by
    intro u p hu
    have hp0 : NonPole M (p 0) := by
      have := hu.1 (Fin.insertNth i false w)
      simpa [replaceEdge, hne, ← hM] using this
    have hp1 : NonPole N (p 1) := by
      have := hu.1 (Fin.insertNth i true w)
      simpa [replaceEdge, ← hN] using this
    have hQ : Q (pull γ b (replaceEdge i w u p)) = 0 := hu.2
    rw [pull_replaceEdge, (hB i w).1, ← hM, ← hN] at hQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hQ
    rw [← bil_mob hp0 hp1, hQ, zero_mul, zero_mul]
  have hd : bilDet (bilMob M N (c i w (pull γ b f))) ≠ 0 := by
    rw [bilDet_bilMob]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero M)
      (Matrix.GeneralLinearGroup.det_ne_zero N)) hdet
  have hd' : ∀ l : K, bilMob M N (c i w (pull γ b g)) ≠ l • bilMob M N (c i w (pull γ b f)) := by
    intro l hl
    rw [← bilMob_smul] at hl
    exact hprop l (bilMob_injective M N hl)
  refine ⟨w, f, hfZ, hfh, g, hgZ, hgh, hfg, (finite_common_zeros hd hd').toFinset,
    fun p hf' hg' ↦ ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨key f p hf', key g p hg'⟩

/-- Over an algebraically closed field, edge-bilinearity and bilinear escape in every direction
imply E1-edge. A criterion: it proves `E1Edge` for no particular equation, no `Consistent5`, and
is not a BHCC result. -/
theorem e1Edge_of_bilinearEscape [IsAlgClosed K] {Q : (Vertex 4 → K) → K}
    (c : Fin 4 → Vertex 3 → (Vertex 4 → K) → Fin 4 → K)
    (hB : ∀ i w, EdgeBilinear Q i w (c i w)) (hE : ∀ i, BilinearEscape Q i (c i)) :
    E1Edge Q :=
  e1Edge_of_finiteEdgeSections (finiteEdgeSections_of_bilinearEscape c hB hE)

/-! ### Polynomials of degree at most one along an edge are edge-bilinear -/

/-- The unit coefficient vector of the monomial `xᵃ yᵇ` (`a, b ≤ 1`). -/
def _p_BHCC_FibreEscape_bvec (a b : ℕ) : Fin 4 → K :=
  ![if a = 1 ∧ b = 1 then 1 else 0, if a = 1 ∧ b = 0 then 1 else 0,
    if a = 0 ∧ b = 1 then 1 else 0, if a = 0 ∧ b = 0 then 1 else 0]

private theorem bil_bvec {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (x y : K) :
    bil (_p_BHCC_FibreEscape_bvec a b) x y = x ^ a * y ^ b := by
  interval_cases a <;> interval_cases b <;> simp [bil, _p_BHCC_FibreEscape_bvec]

private theorem bil_sum {ι : Type*} (s : Finset ι) (F : ι → Fin 4 → K) (x y : K) :
    bil (∑ j ∈ s, F j) x y = ∑ j ∈ s, bil (F j) x y := by
  simp only [bil, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]

private theorem bil_smul (l : K) (c : Fin 4 → K) (x y : K) :
    bil (l • c) x y = l * bil c x y := by
  simp only [bil, Pi.smul_apply, smul_eq_mul]
  ring

/-- The edge coefficients of a polynomial `P` along the `i`-edge `e_w` at `u`: each monomial
contributes its coefficient times its off-edge part at `u`, placed at its edge exponents. -/
noncomputable def edgeCoeffs (i : Fin 4) (w : Vertex 3) (P : MvPolynomial (Vertex 4) K)
    (u : Vertex 4 → K) : Fin 4 → K :=
  ∑ m ∈ P.support, (P.coeff m * ∏ v, if v = Fin.insertNth i false w ∨ v = Fin.insertNth i true w
    then 1 else u v ^ m v) • _p_BHCC_FibreEscape_bvec (m (Fin.insertNth i false w)) (m (Fin.insertNth i true w))

/-- A polynomial of degree at most one in each of the two edge variables is edge-bilinear, with
coefficients `edgeCoeffs` (optional milestone F; a hypothesis-supplier for `BilinearEscape`). -/
theorem edgeBilinear_eval (i : Fin 4) (w : Vertex 3) (P : MvPolynomial (Vertex 4) K)
    (h0 : P.degreeOf (Fin.insertNth i false w) ≤ 1)
    (h1 : P.degreeOf (Fin.insertNth i true w) ≤ 1) :
    EdgeBilinear (fun f ↦ eval f P) i w (edgeCoeffs i w P) := by
  have hne : (Fin.insertNth i false w : Vertex 4) ≠ Fin.insertNth i true w := by
    intro h
    simpa using congrFun h i
  refine ⟨fun u p ↦ ?_, fun u p ↦ ?_⟩
  · simp only [eval_eq', edgeCoeffs, bil_sum, bil_smul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [bil_bvec ((monomial_le_degreeOf _ hm).trans h0) ((monomial_le_degreeOf _ hm).trans h1),
      mul_assoc]
    congr 1
    have hv : ∀ v, replaceEdge i w u p v ^ m v =
        ((if v = Fin.insertNth i false w then p 0 ^ m v else 1) *
          (if v = Fin.insertNth i true w then p 1 ^ m v else 1)) *
        (if v = Fin.insertNth i false w ∨ v = Fin.insertNth i true w then 1 else u v ^ m v) := by
      intro v
      by_cases h2 : v = Fin.insertNth i true w
      · subst h2
        simp [replaceEdge, hne.symm]
      by_cases h3 : v = Fin.insertNth i false w
      · subst h3
        simp [replaceEdge, hne]
      · simp [replaceEdge, h2, h3]
    rw [Finset.prod_congr rfl fun v _ ↦ hv v, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  · unfold edgeCoeffs
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v = Fin.insertNth i false w ∨ v = Fin.insertNth i true w
    · simp only [hv, ite_true]
    · push Not at hv
      simp [hv, replaceEdge]

end BilinearEscape

end IntegrableSystems.BHCC
