/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2Cascade
public import IntegrableSystems.Cube.CountingCompletion

/-!
# The pair algebra behind the `r ≥ 2` DPV ratio lemma

This file formalizes the pure-algebra core of the verified round lemmas
`docs/research/rounds/20261204-O1-dpv-r2-residue/lemma-4.json` and `lemma-5.json`, without any
Zariski density, and then the density bridge from `PolePathPairR2` with dominance kept as an
explicit hypothesis.

Face `i` of the 5-cube is the embedding `ι_i v = Fin.insertNth i true v` (the cube convention of
`polePath_eval_pair_r2` and `polePathVt`). The substitution of the 5-cube variables into
`H : MvPolynomial (Vertex 4) K` on face `i` is `rename ι_i`. The *face-pair identity* for `(i, j)`
is `ρ_i H * ρ_j L = ρ_j H * ρ_i L` in `MvPolynomial (Vertex 5) K`.

## Algebraic core

For `j = i.succAbove p` (so `p = d_i(j)` in the round's notation), the face-pair identity gives,
for every point `w`, `H * σ_p L = σ_p H * L`, where `σ_p` substitutes the constant `w v` for every
`X v` with `v p = false` (the private, non-shared, coordinates of face `i`). The proof substitutes
those constants on the 5-cube side, where they only touch face `i`, and cancels the nonzero
`ρ_j L`. Over an infinite field one picks `w` with `L(w) ≠ 0` and combines the four directions;
the identities compose because `σ_S ∘ σ_T = σ_{S ∪ T}` and `σ_S L ≠ 0`. With all four directions
the substitution fixes only the top variable; after killing the top variable, `H / L` is the
constant `H(w) / L(w)`.

No multiaffinity, homogeneity or characteristic hypothesis is needed: only `K` infinite and the
top-killed `L` nonzero. The top vertex `top4V` is shared by all faces, so the conclusion is about
the top-killed polynomials (`killTop`); for top-independent `H`, `L` it is `H = C μ * L`.

## Main results

* `faceSub`, `FacePairId`, `substOn`, `killTop`: the face substitution, the pair identity, partial
  constant substitution and killing the top variable.
* `facePairId_substOn`: one pair `(i, i.succAbove p)` gives `H * σ_p L = σ_p H * L`.
* `killTop_eq_C_mul_of_facePairs`: covering pairs give `killTop H = C μ * killTop L`.
* `eq_C_mul_of_facePairs`: the top-independent form `H = C μ * L`.
* `polePathPt5`, `polePathVt_eq_polePathPt5`: the pole-path profiles are faces of one 5-cube point.
* `PairDom`: the dominance hypothesis `DOM_ij` (every polynomial in the 23 coordinates of `T_ij`
  vanishing on the image of the good parameters is zero).
* `facePairId_killTop_of_polePathPairR2`: `PolePathPairR2` and `PairDom i j` give the face-pair
  identity for the top-killed pair.
* `killTop_eq_C_mul_of_polePathPairR2`, `eq_C_mul_of_polePathPairR2`: `PolePathPairR2` plus a
  covering family of dominant pairs gives the ratio conclusion.
* `dpvR2RatioLemma_of_pairDom`, `false_of_pairDom`: generic covering dominance (at every `x` off a
  nonzero polynomial) implies `DpvR2RatioLemma h`, hence excludes DPV at `r ≥ 2`. The leading
  forms are top-independent because the complement polynomial is multiaffine in the top variable.

The remaining open input is the dominance hypothesis itself (`PairDom` for a covering family of
pairs at generic `x`); it is not proved here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Faces, face substitution and the pair identity -/

/-- The embedding of face `i`: `v ↦ {i} ∪ e_i(v)`. -/
abbrev faceEmb (i : Fin 5) (v : Vertex 4) : Vertex 5 := Fin.insertNth (α := fun _ ↦ Bool) i true v

/-- The all-true vertex of the 5-cube. -/
abbrev top5V : Vertex 5 := fun _ ↦ true

theorem faceEmb_injective (i : Fin 5) : Injective (faceEmb i) :=
  Fin.insertNth_right_injective (α := fun _ ↦ Bool) (p := i) true

theorem faceEmb_top (i : Fin 5) : faceEmb i top4V = top5V := by
  revert i; decide

theorem faceEmb_ne_top {i : Fin 5} {v : Vertex 4} (hv : v ≠ top4V) : faceEmb i v ≠ top5V := by
  intro h
  apply hv
  funext q
  simpa [faceEmb, Fin.insertNth_apply_succAbove] using congrFun h (i.succAbove q)

/-- The substitution of the 5-cube variables into a polynomial on face `i`. -/
def faceSub (i : Fin 5) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 5) K :=
  rename (faceEmb i)

theorem faceSub_injective (i : Fin 5) : Injective (faceSub (K := K) i) :=
  rename_injective _ (faceEmb_injective i)

/-- The face-pair identity `H(face i) L(face j) = H(face j) L(face i)` as a polynomial identity
in the 5-cube variables. -/
def FacePairId (H L : MvPolynomial (Vertex 4) K) (i j : Fin 5) : Prop :=
  faceSub i H * faceSub j L = faceSub j H * faceSub i L

theorem FacePairId.symm {H L : MvPolynomial (Vertex 4) K} {i j : Fin 5}
    (h : FacePairId H L i j) : FacePairId H L j i := by
  unfold FacePairId at *
  linear_combination -h

/-! ### Partial constant substitution -/

/-- Substitute the constant `w v` for `X v` at every `v` with `S v = true`. -/
def substOn (S : Vertex 4 → Bool) (w : Vertex 4 → K) :
    MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval fun v ↦ if S v then C (w v) else X v

theorem eval_substOn (S : Vertex 4 → Bool) (w : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    eval w (substOn S w P) = eval w P := by
  have h : (aeval w : MvPolynomial (Vertex 4) K →ₐ[K] K).comp (substOn S w) = aeval w := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [substOn, AlgHom.comp_apply, aeval_X]
    split_ifs <;> simp
  simpa [coe_aeval_eq_eval] using congrArg (fun φ ↦ φ P) h

theorem substOn_substOn (S T : Vertex 4 → Bool) (w : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) :
    substOn S w (substOn T w P) = substOn (fun v ↦ S v || T v) w P := by
  have h : (substOn S w).comp (substOn T w) = substOn (fun v ↦ S v || T v) w := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [AlgHom.comp_apply]
    cases hS : S v <;> cases hT : T v <;> simp [substOn, hS, hT]
  exact congrArg (fun φ ↦ φ P) h

/-- Combining two substitution identities, given a point where `L` does not vanish. -/
theorem substOn_or_of {H L : MvPolynomial (Vertex 4) K} {w : Vertex 4 → K} (hw : eval w L ≠ 0)
    {S T : Vertex 4 → Bool}
    (hS : H * substOn S w L = substOn S w H * L) (hT : H * substOn T w L = substOn T w H * L) :
    H * substOn (fun v ↦ S v || T v) w L = substOn (fun v ↦ S v || T v) w H * L := by
  have h2 := congrArg (substOn S w) hT
  simp only [map_mul, substOn_substOn] at h2
  have hne : substOn S w L ≠ 0 := fun h ↦ hw (by rw [← eval_substOn S w L, h, map_zero])
  apply mul_left_cancel₀ hne
  linear_combination substOn (fun v ↦ S v || T v) w L * hS + L * h2

/-! ### One pair of faces -/

/-- **One face pair.** If the face-pair identity holds for `(i, i.succAbove p)` and `L ≠ 0`, then
for every `w`, `H * σ_p L = σ_p H * L`, where `σ_p` substitutes `w` at every vertex `v` with
`v p = false` (the coordinates of face `i` not shared with face `i.succAbove p`). -/
theorem facePairId_substOn {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0) (i : Fin 5) (p : Fin 4)
    (h : FacePairId H L i (i.succAbove p)) (w : Vertex 4 → K) :
    H * substOn (fun v ↦ !v p) w L = substOn (fun v ↦ !v p) w H * L := by
  set j := i.succAbove p with hj
  let τ : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Vertex 5) K :=
    aeval fun S ↦ if S i && !S j then C (w (Fin.removeNth i S)) else X S
  have hτi : ∀ P, τ (faceSub i P) = faceSub i (substOn (fun v ↦ !v p) w P) := by
    intro P
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply (faceSub i)]
    congr 1
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [τ, faceSub, substOn, AlgHom.comp_apply, rename_X, aeval_X, faceEmb, hj,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth_insertNth]
    by_cases hvp : v p = true
    · simp [hvp]
    · simp [hvp]
  have hτj : ∀ P, τ (faceSub j P) = faceSub j P := by
    intro P
    rw [← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp [τ, faceSub, faceEmb]
  have h2 := congrArg τ h
  simp only [FacePairId, map_mul, hτi, hτj] at h h2
  apply faceSub_injective (K := K) i
  have hne : faceSub (K := K) j L ≠ 0 := fun h0 ↦ hL (faceSub_injective j (by rw [h0, map_zero]))
  apply mul_left_cancel₀ hne
  simp only [map_mul]
  linear_combination faceSub i (substOn (fun v ↦ !v p) w L) * h - faceSub i L * h2

/-! ### Killing the top variable -/

/-- Set the top variable to `0`. All faces share the top vertex `ι_i top4V = top5V`, and the
pole-path profiles vanish there. -/
def killTop : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval fun v ↦ if v = top4V then 0 else X v

theorem killTop_killTop (P : MvPolynomial (Vertex 4) K) : killTop (killTop P) = killTop P := by
  have h : (killTop : MvPolynomial (Vertex 4) K →ₐ[K] _).comp killTop = killTop := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [killTop, AlgHom.comp_apply, aeval_X]
    split_ifs with hv <;> simp [hv]
  exact congrArg (fun φ ↦ φ P) h

theorem eval_killTop (y : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    eval y (killTop P) = eval (fun v ↦ if v = top4V then 0 else y v) P := by
  have h : (aeval y : MvPolynomial (Vertex 4) K →ₐ[K] K).comp killTop =
      aeval fun v ↦ if v = top4V then 0 else y v := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [killTop, AlgHom.comp_apply, aeval_X]
    split_ifs <;> simp
  simpa [coe_aeval_eq_eval] using congrArg (fun φ ↦ φ P) h

private theorem allDirs_false_iff (v : Vertex 4) :
    ((((!v 0) || !v 1) || !v 2) || !v 3) = false ↔ v = top4V := by
  revert v; decide

/-! ### The algebraic core -/

/-- **Pair algebra core.** Over an infinite field, if `killTop L ≠ 0` and for every direction
`p : Fin 4` the face-pair identity holds for some pair `(i, j)` with `j = i.succAbove p` or
`i = j.succAbove p` (`p = d_i(j)` or `p = d_j(i)`), then `killTop H = C μ * killTop L`. -/
theorem killTop_eq_C_mul_of_facePairs [Infinite K] {H L : MvPolynomial (Vertex 4) K}
    (hL : killTop L ≠ 0)
    (hcov : ∀ p : Fin 4, ∃ i j : Fin 5, FacePairId H L i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    ∃ μ : K, killTop H = C μ * killTop L := by
  classical
  have hL0 : L ≠ 0 := fun h ↦ hL (by rw [h, map_zero])
  obtain ⟨z, hz⟩ : ∃ z : Vertex 4 → K, eval z (killTop L) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (MvPolynomial.funext fun z ↦ by simp [hcon z])
  set w : Vertex 4 → K := fun v ↦ if v = top4V then 0 else z v with hw_def
  have hw : eval w L ≠ 0 := by rwa [← eval_killTop]
  have hdir : ∀ p : Fin 4, H * substOn (fun v ↦ !v p) w L = substOn (fun v ↦ !v p) w H * L := by
    intro p
    obtain ⟨i, j, hij, hp | hp⟩ := hcov p
    · subst hp
      exact facePairId_substOn hL0 i p hij w
    · subst hp
      exact facePairId_substOn hL0 j p hij.symm w
  have h01 := substOn_or_of hw (hdir 0) (hdir 1)
  have h012 := substOn_or_of hw h01 (hdir 2)
  have hall := substOn_or_of hw h012 (hdir 3)
  set S : Vertex 4 → Bool := fun v ↦ (((!v 0) || !v 1) || !v 2) || !v 3 with hS
  have hconst : ∀ P, killTop (substOn S w P) = C (eval w P) := by
    intro P
    have h : (killTop : MvPolynomial (Vertex 4) K →ₐ[K] _).comp (substOn S w) =
        (Algebra.ofId K (MvPolynomial (Vertex 4) K)).comp (aeval w) := by
      refine MvPolynomial.algHom_ext fun v ↦ ?_
      simp only [killTop, substOn, AlgHom.comp_apply, aeval_X, Algebra.ofId_apply,
        algebraMap_eq]
      by_cases hv : v = top4V
      · have hSv : S v = false := (allDirs_false_iff v).mpr hv
        subst hv
        simp [hSv, hw_def]
      · have hSv : S v = true := by
          rcases hb : S v
          · exact absurd ((allDirs_false_iff v).mp hb) hv
          · rfl
        simp [hSv]
    simpa [coe_aeval_eq_eval] using congrArg (fun φ ↦ φ P) h
  have hk := congrArg killTop hall
  simp only [map_mul] at hk
  rw [hconst, hconst] at hk
  refine ⟨eval w H / eval w L, ?_⟩
  have hCa : C (eval w L) * C (eval w L)⁻¹ = (1 : MvPolynomial (Vertex 4) K) := by
    rw [← C_mul, mul_inv_cancel₀ hw, C_1]
  rw [div_eq_mul_inv, C_mul]
  linear_combination C (eval w L)⁻¹ * hk - killTop H * hCa

/-- **Pair algebra core, top-independent form.** For `H`, `L` not involving the top variable
(`killTop H = H`, `killTop L = L`) with `L ≠ 0`, covering face-pair identities give
`H = C μ * L`. -/
theorem eq_C_mul_of_facePairs [Infinite K] {H L : MvPolynomial (Vertex 4) K}
    (hHt : killTop H = H) (hLt : killTop L = L) (hL : L ≠ 0)
    (hcov : ∀ p : Fin 4, ∃ i j : Fin 5, FacePairId H L i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    ∃ μ : K, H = C μ * L := by
  obtain ⟨μ, hμ⟩ := killTop_eq_C_mul_of_facePairs (by rwa [hLt]) hcov
  exact ⟨μ, by rwa [hHt, hLt] at hμ⟩

/-! ### The density bridge from `PolePathPairR2` -/

/-- The pole-path profile as one point of the 5-cube: the value at a vertex `S` of every face
containing `S` (`0` at the top). -/
def polePathPt5 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K)
    (S : Vertex 5) : K :=
  (if Cube.weight S < 4 then η S
    else if Cube.weight S = 4 then
      -(offM R (layB (x 0) (x 1) (x 2) (x 3)) η (missCoord S) *
            eval (lower4 (layB (x 0) (x 1) (x 2) (x 3)) (missCoord S)) (pderiv top4V R) -
          eval (lower4 (layB (x 0) (x 1) (x 2) (x 3)) (missCoord S)) (killVarBT top4V R) *
            offN R (layB (x 0) (x 1) (x 2) (x 3)) η (missCoord S)) /
        eval (lower4 (layB (x 0) (x 1) (x 2) (x 3)) (missCoord S)) (pderiv top4V R) ^ 2
    else 0) +
  if Cube.weight S = 4 then
    -(eval (lowEta η (missCoord S))
        (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) /
      (eval (midTriple x) (allDegAlpha R) * (eval (midTriple x) (allDegAlpha R) * t +
        poleCForm R (xShift0 R x 0) (missCoord S) η)))
  else 0

/-- The pole-path profile of face `i` is the restriction of `polePathPt5` to face `i`. -/
theorem polePathVt_eq_polePathPt5 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (t : K) (i : Fin 5) (v : Vertex 4) :
    polePathVt R x η t i v = polePathPt5 R x η t (faceEmb i v) := by
  have hw : Cube.weight (Fin.insertNth i true v : Vertex 5) = 1 + Cube.weight v := by
    simpa using CountingCompletion.weight_insertNth i true v
  have h3 : (Cube.weight v = 3) ↔ (Cube.weight (Fin.insertNth i true v : Vertex 5) = 4) := by
    rw [hw]; omega
  unfold polePathVt polePathPt5 tauUp
  simp only [faceEmb, h3]

theorem polePathPt5_top (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (t : K) : polePathPt5 R x η t top5V = 0 := by
  have h5 : Cube.weight top5V = 5 := by decide
  simp [polePathPt5, h5]

theorem eval_faceSub_killTop_polePathPt5 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (t : K) (i : Fin 5) (P : MvPolynomial (Vertex 4) K) :
    eval (polePathPt5 R x η t) (faceSub i (killTop P)) = eval (polePathVt R x η t i) P := by
  rw [faceSub, eval_rename, eval_killTop]
  refine congrArg (fun y ↦ eval y P) (funext fun v ↦ ?_)
  simp only [Function.comp_apply]
  rw [polePathVt_eq_polePathPt5]
  by_cases hv : v = top4V
  · subst hv; simp [faceEmb_top, polePathPt5_top]
  · simp [hv]

/-- The parameters `(η, t)` off the five poles (the genericity condition of `PolePathPairR2`). -/
def PolePathGood (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K) :
    Prop :=
  ∀ m : Fin 5, eval (midTriple x) (allDegAlpha R) * t + poleCForm R (xShift0 R x 0) m η ≠ 0

/-- The 23 coordinates of the shared-coordinate space `T_ij`: the non-top vertices of the 5-cube
lying on face `i` or on face `j`. -/
def pairVerts (i j : Fin 5) : Set (Vertex 5) := {S | S ≠ top5V ∧ (S i = true ∨ S j = true)}

/-- **The dominance hypothesis `DOM_ij`** (round lemma 4/5): the map
`(η, t) ↦ (u_i, u_j)` from the good parameters to `T_ij` has Zariski-dense image, i.e. every
polynomial in the coordinates of `T_ij` that vanishes at every good `polePathPt5 R x η t` is zero.
This is an explicit hypothesis; it is not proved here. -/
def PairDom (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i j : Fin 5) : Prop :=
  ∀ Ψ ∈ supported K (pairVerts i j),
    (∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t → eval (polePathPt5 R x η t) Ψ = 0) →
      Ψ = 0

theorem faceSub_killTop_mem_supported (i : Fin 5) (P : MvPolynomial (Vertex 4) K) :
    faceSub i (killTop P) ∈ supported K {S : Vertex 5 | S ≠ top5V ∧ S i = true} := by
  have h : (faceSub i).comp (killTop : MvPolynomial (Vertex 4) K →ₐ[K] _) =
      aeval fun v ↦ if v = top4V then 0 else X (faceEmb i v) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [killTop, faceSub, AlgHom.comp_apply, aeval_X]
    split_ifs <;> simp
  rw [← AlgHom.comp_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact Subalgebra.algebraMap_mem (supported K {S : Vertex 5 | S ≠ top5V ∧ S i = true}) a
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rw [aeval_X]
    split_ifs with hv
    · exact Subalgebra.zero_mem _
    · exact X_mem_supported.mpr ⟨faceEmb_ne_top hv, by simp [faceEmb]⟩

/-- **Density bridge for one pair.** `PolePathPairR2` and `DOM_ij` give the face-pair identity
for the top-killed pair as a polynomial identity in the 5-cube variables. -/
theorem facePairId_killTop_of_polePathPairR2 {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {H L : MvPolynomial (Vertex 4) K} (hpair : PolePathPairR2 R x H L) {i j : Fin 5}
    (hdom : PairDom R x i j) : FacePairId (killTop H) (killTop L) i j := by
  unfold FacePairId
  rw [← sub_eq_zero]
  have hi : supported K {S : Vertex 5 | S ≠ top5V ∧ S i = true} ≤ supported K (pairVerts i j) :=
    supported_mono fun S hS ↦ ⟨hS.1, Or.inl hS.2⟩
  have hj : supported K {S : Vertex 5 | S ≠ top5V ∧ S j = true} ≤ supported K (pairVerts i j) :=
    supported_mono fun S hS ↦ ⟨hS.1, Or.inr hS.2⟩
  apply hdom
  · exact sub_mem
      (Subalgebra.mul_mem _ (hi (faceSub_killTop_mem_supported i H))
        (hj (faceSub_killTop_mem_supported j L)))
      (Subalgebra.mul_mem _ (hj (faceSub_killTop_mem_supported j H))
        (hi (faceSub_killTop_mem_supported i L)))
  · intro η t ht
    simp only [map_sub, map_mul, eval_faceSub_killTop_polePathPt5]
    exact sub_eq_zero.mpr (hpair i j η t ht)

/-- **`PolePathPairR2` plus covering dominance gives the ratio conclusion** (top-killed form).
At a fixed `x`, if `H`, `L` satisfy the pole-path pair identity, `killTop L ≠ 0`, and for every
direction `p` some pair `(i, j)` with `p = d_i(j)` or `p = d_j(i)` satisfies `DOM_ij`, then
`killTop H = C μ * killTop L`. -/
theorem killTop_eq_C_mul_of_polePathPairR2 [Infinite K] {R : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} {H L : MvPolynomial (Vertex 4) K} (hpair : PolePathPairR2 R x H L)
    (hL : killTop L ≠ 0)
    (hcov : ∀ p : Fin 4, ∃ i j : Fin 5, PairDom R x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    ∃ μ : K, killTop H = C μ * killTop L := by
  have h := killTop_eq_C_mul_of_facePairs (H := killTop H) (L := killTop L)
    (by rwa [killTop_killTop]) fun p ↦ by
      obtain ⟨i, j, hd, hp⟩ := hcov p
      exact ⟨i, j, facePairId_killTop_of_polePathPairR2 hpair hd, hp⟩
  simpa only [killTop_killTop] using h

/-- **`PolePathPairR2` plus covering dominance gives `H = C μ * L`** for top-independent `H`, `L`
with `L ≠ 0`: the conclusion of `DpvR2RatioLemma` at one point `x`, with `DOM` explicit. -/
theorem eq_C_mul_of_polePathPairR2 [Infinite K] {R : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} {H L : MvPolynomial (Vertex 4) K} (hpair : PolePathPairR2 R x H L)
    (hHt : killTop H = H) (hLt : killTop L = L) (hL : L ≠ 0)
    (hcov : ∀ p : Fin 4, ∃ i j : Fin 5, PairDom R x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    ∃ μ : K, H = C μ * L := by
  obtain ⟨μ, hμ⟩ := killTop_eq_C_mul_of_polePathPairR2 hpair (by rwa [hLt]) hcov
  exact ⟨μ, by rwa [hHt, hLt] at hμ⟩

/-! ### Top-independence of the leading forms and the plug-in for `DpvR2RatioLemma` -/

/-- The non-top vertices of the 4-cube. -/
def nonTop4 : Set (Vertex 4) := {v | v ≠ top4V}

theorem killTop_eq_self_of_mem_supported {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K nonTop4) : killTop P = P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  change killTop (rename ((↑) : nonTop4 → Vertex 4) P') = rename ((↑) : nonTop4 → Vertex 4) P'
  rw [← AlgHom.comp_apply]
  have h : (killTop : MvPolynomial (Vertex 4) K →ₐ[K] _).comp (rename ((↑) : nonTop4 → Vertex 4)) =
      rename ((↑) : nonTop4 → Vertex 4) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    have hv : (v : Vertex 4) ≠ top4V := v.2
    simp [killTop, hv]
  rw [h]

theorem eval₂_C_mem_supported {σ : Type*} {s : Set σ} {g : σ → MvPolynomial σ K}
    (hg : ∀ v, g v ∈ supported K s) (P : MvPolynomial σ K) :
    eval₂ C g P ∈ supported K s := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact Subalgebra.algebraMap_mem (supported K s) a
  | add p q hp hq => rw [eval₂_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp => rw [eval₂_mul, eval₂_X]; exact Subalgebra.mul_mem _ hp (hg v)

theorem killVarBT_top_mem_supported (P : MvPolynomial (Vertex 4) K) :
    killVarBT top4V P ∈ supported K nonTop4 := by
  refine eval₂_C_mem_supported (fun v ↦ ?_) P
  by_cases hv : v = top4V
  · subst hv; rw [Function.update_self]; exact Subalgebra.zero_mem _
  · rw [Function.update_of_ne hv]; exact X_mem_supported.mpr hv

theorem pderiv_top_mem_supported {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1) :
    pderiv top4V P ∈ supported K nonTop4 := by
  rw [mem_supported]
  intro v hv
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hv
  intro hvt
  subst hvt
  exact hv (degreeOf_pderiv_self_eq_zero_bt hP)

theorem topAt_mem_supported {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1) (c : K) :
    topAt c P ∈ supported K nonTop4 :=
  Subalgebra.add_mem _ (killVarBT_top_mem_supported P)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem (supported K nonTop4) c)
      (pderiv_top_mem_supported hP))

theorem shiftPolyBT_mem_supported (U : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K nonTop4) : shiftPolyBT U P ∈ supported K nonTop4 := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  unfold shiftPolyBT
  change eval₂ C (fun v ↦ X v + C (U v)) (rename ((↑) : nonTop4 → Vertex 4) P') ∈
    supported K nonTop4
  rw [eval₂_rename]
  have hS : ∀ v : nonTop4, (X (v : Vertex 4) + C (U v) : MvPolynomial (Vertex 4) K) ∈
      supported K nonTop4 :=
    fun v ↦ Subalgebra.add_mem _ (X_mem_supported.mpr v.2)
      (Subalgebra.algebraMap_mem (supported K nonTop4) (U v))
  induction P' using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact Subalgebra.algebraMap_mem (supported K nonTop4) a
  | add p q hp hq => rw [eval₂_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp => rw [eval₂_mul, eval₂_X]; exact Subalgebra.mul_mem _ hp (hS v)

theorem homogPartBT_mem_supported (d : ℕ) {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K nonTop4) : homogPartBT d P ∈ supported K nonTop4 := by
  rw [mem_supported] at hP ⊢
  intro v hv
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hv
  obtain ⟨m, hm, hvm⟩ := hv
  rw [mem_support_iff, coeff_homogPartBT] at hm
  have hm' : m ∈ P.support := by
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  exact hP (by rw [Finset.mem_coe, mem_vars_iff_mem_support]; exact ⟨m, hm', hvm⟩)

/-- **Plug-in for `DpvR2RatioLemma`.** If, at every `x` off a nonzero polynomial, every direction
`p : Fin 4` has a pair `(i, j)` with `p = d_i(j)` or `p = d_j(i)` satisfying `DOM_ij`, then
`DpvR2RatioLemma h` holds. The leading forms are top-independent (multiaffinity in the top
variable) and `L ≠ 0` (it is a leading form). -/
theorem dpvR2RatioLemma_of_pairDom [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hdom : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      ∀ p : Fin 4, ∃ i j : Fin 5,
        PairDom (complementPoly Q) x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) :
    DpvR2RatioLemma h := by
  obtain ⟨F, hF, hFx⟩ := hdom
  refine ⟨F, hF, fun x hx c k a_ord _ ha hpair ↦ ?_⟩
  have hMA : (complementPoly Q).degreeOf top4V ≤ 1 := (dpvCandR h).multiAffine top4V
  exact eq_C_mul_of_polePathPairR2 hpair
    (killTop_eq_self_of_mem_supported (homogPartBT_mem_supported _
      (shiftPolyBT_mem_supported _ (topAt_mem_supported hMA c))))
    (killTop_eq_self_of_mem_supported (homogPartBT_mem_supported _
      (shiftPolyBT_mem_supported _ (pderiv_top_mem_supported hMA))))
    ha.1 (hFx x hx)

/-- **DPV at `r ≥ 2` modulo generic covering dominance.** A `DoublePoleVanishData` polynomial
with `2 ≤ globalMinOrderBT (dpvCandR h)` for which a covering family of face pairs is dominant
(`DOM_ij`) at generic `x` does not exist. -/
theorem false_of_pairDom [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hdom : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      ∀ p : Fin 4, ∃ i j : Fin 5,
        PairDom (complementPoly Q) x i j ∧ (j = i.succAbove p ∨ i = j.succAbove p)) : False :=
  false_of_dpvR2RatioLemma h hr2 (dpvR2RatioLemma_of_pairDom h hdom)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
