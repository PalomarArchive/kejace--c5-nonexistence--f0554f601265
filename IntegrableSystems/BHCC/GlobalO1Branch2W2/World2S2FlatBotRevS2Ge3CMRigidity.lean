/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3BottomInfinity
public import IntegrableSystems.BHCC.B3aForm

/-!
# CM-1 rigidity: Theorem A (J-side)

This file formalizes the J-side of Theorem A of the round
`docs/research/rounds/20261205-O1-cm-rigidity-thmA/` (objective LO-CM-1 of
`scripts/cas/o1-cm-rigidity/results/LEAN-OBJECTIVES.md`).

## The CM-1 class

Put `b = 0000`, `t = 1111`, `c = 0111` and `c' = 1000`. A polynomial `R` on the 4-cube is in the
CM-1 normal form if
`R = c₁₁ (X_b - X_c') (X_t - X_c) + D`
with `c₁₁` and `D` free of `X_b` and `X_t` (`cm1Form`). The round states the normal form with
`c₁₁` also free of `X_c` and `X_c'`; the proof below does not need that, so the hypothesis is
dropped. Let `J = (X_0011 - X_1011, X_0101 - X_1101, X_0110 - X_1110)` (`cm1J`).

## Theorem A (J-side)

Over an infinite field, let `R` be multiaffine, in the CM-1 normal form with `c₁₁ ≠ 0`, and let
`polyFn R` be `Consistent5`. Then `D ∈ J` (`cm1_D_mem_J`), and `c₁₁ ∉ J` forces `D = 0`
(`cm1_D_eq_zero_of_c11_notMem_J`). An irreducible member with `c₁₁ ∉ J` does not exist
(`cm1_not_irreducible_of_c11_notMem_J`).

## LO-CM-0 and LO-CM-5

* `cm1Form_of_botTop`: a multiaffine `R` with `c₁₀ = -X_c c₁₁` and `c₀₁ = -X_c' c₁₁` is in the
  normal form with `c₁₁ = botTopC11 R`, `D = c₀₀ - X_c X_c' c₁₁`; `botTopC11_free_cm1C`: then
  `c₁₁ ≠ 0` is also free of `X_c` and `X_c'`.
* `cm1Form.irreducible_imp`: an irreducible member has `D ≠ 0` and no common nonunit factor of
  `c₁₁` and `D` (the converse, via Gauss's lemma, is not formalized).
* `cm1_allDegAlpha`, `cm1_allDegDisc`: on the layered plane `α = c₁₁` and `Δ = c₁₁ · D`;
  `cm1_layered_D_eq_zero`, `dpv_cm1_layered_D_eq_zero` (LO-CM-5): the DPV fields `hΔ`, `hα`
  force `D = 0` on the layered plane, for `Q` or `complementPoly Q` in the normal form.

## Not formalized here

Theorem A′ (`D ≠ 0`, `gcd(c₁₁, D) = 1` imply `∂_1011 c₁₁ ∈ J` and `∂_0100 c₁₁ ∈ J′`) needs the
first-order term of the `X_∅ → ∞` expansion of the actual upper faces (the Γ identities) and
the arbitrary-support complement theorem (draft 1, Lemma 9). The J′-half of Theorem A needs one
of regularity, `Consistent5 (polyFn (complementPoly R))`, or coprimality.

## Proof

1. The pairs at infinity of the lower faces are computed from the normal form
   (`eval_lowerAInf4_cm1`, `eval_lowerBInf4_cm1`): `lowerAInf4 m` is `c₁₁` on the lower face `m`
   (the substitution `cm1Lam m`), and `lowerBInf4 m = -X_{ins(m,0,c)} · lowerAInf4 m`. Hence the
   lower top at infinity is the coordinate `X_{ins(m,0,c)}`, and on the good set the profile
   `psiInf` of upper face `i` is the coordinate substitution `cm1Psi i` (`psiInf_cm1`).
2. Lemma INF (`psiInf_cross`) becomes, since the `X_c` slot of every face carries the same
   coordinate `X_00111`, the identity `D(Ψ_i) A(Ψ_j) = D(Ψ_j) A(Ψ_i)` with `A = c₁₁ (X_b - X_c')`
   on the good set, and a polynomial identity because the good set is the complement of the
   hypersurface `∏_m c₁₁(λ_m) = 0` (`cm1_cross_poly`).
3. `X_{e_i}` (`e_i = Ψ_i(b)`) occurs only in `A(Ψ_i)`. The derivative in `X_{e_i}` gives
   `c₁₁(Ψ_i) D(Ψ_j) = 0` for `i ≠ j` (`cm1_c11_mul_D_eq_zero`).
4. `Ψ_0` is injective, and the kernel of `Ψ_1` on the polynomials free of `X_t` is contained in
   `J` (`mem_cm1J_of_rename_psi1_eq_zero`). The finite facts about the index maps are `decide`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (InitialVertex 4) K

/-! ### Vertices, index maps and the ideal `J` -/

/-- The vertex `c = 0111` of the CM-1 class. -/
def cm1C : Vertex 4 := ![false, true, true, true]

/-- The vertex `c' = 1000` of the CM-1 class. -/
def cm1C' : Vertex 4 := ![true, false, false, false]

/-- The vertex of the 4-cube with the listed bits (bit string order). -/
def vtx4 (b0 b1 b2 b3 : Bool) : Vertex 4 := ![b0, b1, b2, b3]

/-- The ideal `J = (X_0011 - X_1011, X_0101 - X_1101, X_0110 - X_1110)`. -/
def cm1J : Ideal (MvPolynomial (Vertex 4) K) :=
  Ideal.span {X (vtx4 false false true true) - X (vtx4 true false true true),
    X (vtx4 false true false true) - X (vtx4 true true false true),
    X (vtx4 false true true false) - X (vtx4 true true true false)}

/-- The variables other than `X_b` and `X_t`. -/
def cm1Free : Set (Vertex 4) := {v | v ≠ bot4V ∧ v ≠ top4V}

theorem weight_insertNth_false_cm1C (m : Fin 5) :
    Cube.weight (Fin.insertNth m false cm1C : Vertex 5) < 4 := by
  revert m; decide

theorem weight_insertNth_true_bot4V (m : Fin 5) :
    Cube.weight (Fin.insertNth m true bot4V : Vertex 5) < 4 := by
  revert m; decide

theorem weight_insertNth_false_lt (m : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by
  revert m v; decide

/-- The index map of lower face `m`: `v ↦ ins(m, 0, v)` on the non-top slots; the top slot goes
to `ins(m, 1, b)`, which keeps the map injective. -/
def cm1Lam (m : Fin 5) (v : Vertex 4) : InitialVertex 4 :=
  if h : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 then ⟨_, h⟩
  else ⟨_, weight_insertNth_true_bot4V m⟩

/-- The coordinate profile `Ψ_i` of upper face `i` in the CM-1 class: `ins(i, 1, v)` at the
slots of 5-cube weight below four, `ins(m, 0, c)` at the slot whose 5-cube vertex misses `m`, and
the bottom `∅` at the top (a placeholder that keeps `Ψ_0` injective). -/
def cm1Psi (i : Fin 5) (v : Vertex 4) : InitialVertex 4 :=
  if h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 then ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then
    ⟨_, weight_insertNth_false_cm1C (missCoord (Fin.insertNth i true v))⟩
  else botI

/-- The representative map of the fibres of `Ψ_1`: `1011 ↦ 0011`, `1101 ↦ 0101`,
`1110 ↦ 0110`, identity elsewhere. -/
def cm1Sigma (v : Vertex 4) : Vertex 4 :=
  if v = vtx4 true false true true then vtx4 false false true true
  else if v = vtx4 true true false true then vtx4 false true false true
  else if v = vtx4 true true true false then vtx4 false true true false
  else v

/-! ### Finite facts (decided) -/

theorem cm1Lam_injective (m : Fin 5) : Injective (cm1Lam m) := by
  have h : ∀ m : Fin 5, ∀ v w : Vertex 4, cm1Lam m v = cm1Lam m w → v = w := by decide
  exact h m

theorem cm1Psi_zero_injective : Injective (cm1Psi 0) := by
  have h : ∀ v w : Vertex 4, cm1Psi 0 v = cm1Psi 0 w → v = w := by decide
  exact h

/-- `X_{e_i}`, `e_i = Ψ_i(b)`, occurs in no other slot of any face. -/
theorem cm1Psi_eq_bot_iff : ∀ (i j : Fin 5) (v : Vertex 4),
    cm1Psi j v = cm1Psi i bot4V → j = i ∧ v = bot4V := by
  decide

/-- The `X_c` slot of every face carries the same coordinate `X_00111`. -/
theorem cm1Psi_cm1C : ∀ i : Fin 5, cm1Psi i cm1C = cm1Psi 0 cm1C := by
  decide

/-- The fibres of `Ψ_1` on the non-top slots are the three index pairs of `J`. -/
theorem cm1Psi_one_fibre : ∀ w w' : Vertex 4, w ≠ top4V → cm1Psi 1 w' = cm1Psi 1 w →
    cm1Sigma w' = cm1Sigma w := by
  decide

theorem bot4V_ne_cm1C' : bot4V ≠ cm1C' := by decide
theorem top4V_ne_cm1C' : top4V ≠ cm1C' := by decide
theorem top4V_ne_cm1C : top4V ≠ cm1C := by decide
theorem bot4V_ne_cm1C : bot4V ≠ cm1C := by decide
theorem bot4V_ne_top4V' : bot4V ≠ top4V := by decide

/-! ### Polynomial helpers -/

theorem eval_eq_of_mem_supported {σ : Type*} {s : Set σ} {P : MvPolynomial σ K}
    (hP : P ∈ supported K s) {x y : σ → K} (h : ∀ v ∈ s, x v = y v) :
    eval x P = eval y P := by
  rw [mem_supported] at hP
  exact hom_congr_vars (by ext; simp) (fun v hv _ ↦ by simpa using h v (hP hv)) rfl

theorem pderiv_rename_eq_zero {σ τ : Type*} [DecidableEq τ] {f : σ → τ} {u : τ}
    {P : MvPolynomial σ K} (h : ∀ v ∈ P.vars, f v ≠ u) : pderiv u (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hu ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename f P hu)
  exact h v hv rfl

theorem X_sub_X_cm1Sigma_mem (v : Vertex 4) :
    (X v - X (cm1Sigma v) : MvPolynomial (Vertex 4) K) ∈ cm1J := by
  unfold cm1Sigma
  split_ifs with h1 h2 h3
  · subst h1
    rw [← neg_sub]
    exact neg_mem (Ideal.subset_span (by simp))
  · subst h2
    rw [← neg_sub]
    exact neg_mem (Ideal.subset_span (by simp))
  · subst h3
    rw [← neg_sub]
    exact neg_mem (Ideal.subset_span (by simp))
  · simp

theorem sub_rename_cm1Sigma_mem (P : MvPolynomial (Vertex 4) K) :
    P - rename cm1Sigma P ∈ cm1J := by
  rw [← Ideal.Quotient.eq]
  have h : (Ideal.Quotient.mkₐ K cm1J).comp (rename cm1Sigma) = Ideal.Quotient.mkₐ K cm1J := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr (X_sub_X_cm1Sigma_mem v)).symm
  have := congrArg (fun φ ↦ φ P) h
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm

/-- **The kernel of `Ψ_1`.** A polynomial free of `X_t` killed by `Ψ_1` lies in `J`. -/
theorem mem_cm1J_of_rename_psi1_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K nonTop4) (h0 : rename (cm1Psi 1) P = 0) : P ∈ cm1J := by
  classical
  set g : InitialVertex 4 → Vertex 4 := fun u ↦ cm1Sigma (Function.invFun (cm1Psi 1) u)
  have hg : rename (g ∘ cm1Psi 1) P = rename cm1Sigma P := by
    rw [mem_supported] at hP
    refine hom_congr_vars (f₁ := (rename (g ∘ cm1Psi 1)).toRingHom)
      (f₂ := (rename cm1Sigma).toRingHom) (by ext; simp) (fun v hv _ ↦ ?_) rfl
    have hvt : v ≠ top4V := hP hv
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, comp_apply, g]
    congr 1
    exact cm1Psi_one_fibre v _ hvt (Function.invFun_eq ⟨v, rfl⟩)
  have hz : rename cm1Sigma P = 0 := by
    rw [← hg, ← rename_rename, h0, map_zero]
  simpa [hz] using sub_rename_cm1Sigma_mem P

/-! ### The CM-1 normal form -/

/-- `R` is in the CM-1 normal form with coefficients `c₁₁` and `D`. -/
structure cm1Form (R c11 D : MvPolynomial (Vertex 4) K) : Prop where
  eq : R = c11 * (X bot4V - X cm1C') * (X top4V - X cm1C) + D
  c11_mem : c11 ∈ supported K cm1Free
  D_mem : D ∈ supported K cm1Free

variable {R c11 D : MvPolynomial (Vertex 4) K}

theorem cm1Free_subset_nonTop : cm1Free ⊆ nonTop4 := fun _ hv ↦ hv.2

/-- Evaluation of `R` with any bottom value. -/
theorem cm1Form.eval_update_bot (hF : cm1Form R c11 D) (y : Vertex 4 → K) (s : K) :
    eval (update y bot4V s) R =
      eval y c11 * (s - y cm1C') * (y top4V - y cm1C) + eval y D := by
  have hy : ∀ v ∈ cm1Free, update y bot4V s v = y v := fun v hv ↦ update_of_ne hv.1 _ _
  rw [hF.eq]
  simp only [map_add, map_mul, map_sub, eval_X, update_self,
    update_of_ne bot4V_ne_top4V'.symm, update_of_ne bot4V_ne_cm1C'.symm,
    update_of_ne bot4V_ne_cm1C.symm,
    eval_eq_of_mem_supported hF.c11_mem hy, eval_eq_of_mem_supported hF.D_mem hy]

/-- Evaluation of `R` with any top value. -/
theorem cm1Form.eval_update_top (hF : cm1Form R c11 D) (y : Vertex 4 → K) (s : K) :
    eval (update y top4V s) R =
      eval y c11 * (y bot4V - y cm1C') * (s - y cm1C) + eval y D := by
  have hy : ∀ v ∈ cm1Free, update y top4V s v = y v := fun v hv ↦ update_of_ne hv.2 _ _
  rw [hF.eq]
  simp only [map_add, map_mul, map_sub, eval_X, update_self,
    update_of_ne bot4V_ne_top4V', update_of_ne top4V_ne_cm1C'.symm,
    update_of_ne top4V_ne_cm1C.symm,
    eval_eq_of_mem_supported hF.c11_mem hy, eval_eq_of_mem_supported hF.D_mem hy]

/-! ### Step 1: the lower faces at infinity -/

theorem lowerVec4_of_ne_top (c : 𝓡) (m : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    lowerVec4 c m v = X (cm1Lam m v) := by
  have h := weight_insertNth_false_lt m v hv
  simp only [lowerVec4, cm1Lam, h, ↓reduceDIte]

theorem lowerVec4_top (c : 𝓡) (m : Fin 5) : lowerVec4 c m top4V = c := by
  have h : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by
    rw [weight_insertNth_false_top]; omega
  simp only [lowerVec4, h, ↓reduceDIte]

/-- `homog4` with the bottom pair `(1, 0)` and all other denominators `1` is the bottom slope. -/
theorem homog4_bot_slope {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q) (n : Vertex 4 → K) :
    homog4 Q (update n bot4V 1) (update 1 bot4V 0) =
      Q (update n bot4V 1) - Q (update n bot4V 0) := by
  rw [homog4_update_at Q n 1 bot4V 1 0, show update (1 : Vertex 4 → K) bot4V 1 = 1 from
    update_eq_self _ _, homog4_one hQ, homog4_one hQ]
  ring

private theorem eval_lowerInf_aux (hMA : IsMultiAffine R) (a : InitialData 4 K) (c : 𝓡)
    (m : Fin 5) :
    eval a (homog4 (polyFn R) (update (lowerVec4 c m) bot4V 1) (update 1 bot4V 0)) =
      polyFn R (update (fun v ↦ eval a (lowerVec4 c m v)) bot4V 1) -
        polyFn R (update (fun v ↦ eval a (lowerVec4 c m v)) bot4V 0) := by
  rw [eval_homog4, ← homog4_bot_slope (multiAffine4_polyFn hMA)]
  congr 1
  · funext v
    by_cases hv : v = bot4V
    · subst hv; simp
    · simp [update_of_ne hv]
  · funext v
    by_cases hv : v = bot4V
    · subst hv; simp
    · simp [update_of_ne hv]

private theorem eval_lowerVec4_c11 (hF : cm1Form R c11 D) (a : InitialData 4 K) (c : 𝓡)
    (m : Fin 5) :
    eval (fun v ↦ eval a (lowerVec4 c m v)) c11 = eval a (rename (cm1Lam m) c11) := by
  rw [eval_rename]
  refine eval_eq_of_mem_supported hF.c11_mem fun v hv ↦ ?_
  simp [lowerVec4_of_ne_top c m hv.2]

private theorem eval_lowerVec4_cm1C (a : InitialData 4 K) (c : 𝓡) (m : Fin 5) :
    eval a (lowerVec4 c m cm1C) = a ⟨_, weight_insertNth_false_cm1C m⟩ := by
  rw [lowerVec4_of_ne_top c m top4V_ne_cm1C.symm]
  simp [cm1Lam, weight_insertNth_false_cm1C m]

/-- `lowerBInf4 m = -X_{ins(m,0,c)} · c₁₁(λ_m)` at every point. -/
theorem eval_lowerBInf4_cm1 (hMA : IsMultiAffine R) (hF : cm1Form R c11 D)
    (a : InitialData 4 K) (m : Fin 5) :
    eval a (lowerBInf4 (polyFn R) m) =
      -(a ⟨_, weight_insertNth_false_cm1C m⟩ * eval a (rename (cm1Lam m) c11)) := by
  rw [lowerBInf4, eval_lowerInf_aux hMA, polyFn, polyFn, hF.eval_update_bot,
    hF.eval_update_bot, eval_lowerVec4_c11 hF, eval_lowerVec4_cm1C, lowerVec4_top]
  simp only [map_zero]
  ring

/-- `lowerAInf4 m = c₁₁(λ_m)` at every point. -/
theorem eval_lowerAInf4_cm1 (hMA : IsMultiAffine R) (hF : cm1Form R c11 D)
    (a : InitialData 4 K) (m : Fin 5) :
    eval a (lowerAInf4 (polyFn R) m) = eval a (rename (cm1Lam m) c11) := by
  rw [lowerAInf4, map_sub, eval_lowerBInf4_cm1 hMA hF, eval_lowerInf_aux hMA, polyFn, polyFn,
    hF.eval_update_bot, hF.eval_update_bot, eval_lowerVec4_c11 hF, eval_lowerVec4_cm1C,
    lowerVec4_top]
  simp only [map_one]
  ring

/-- On the good set, the lower top at infinity of face `m` is the coordinate `X_{ins(m,0,c)}`. -/
theorem ttInf4_cm1 (hMA : IsMultiAffine R) (hF : cm1Form R c11 D) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (m : Fin 5) :
    ttInf4 (polyFn R) m a = a ⟨_, weight_insertNth_false_cm1C m⟩ := by
  have h := ha m
  rw [eval_lowerAInf4_cm1 hMA hF] at h
  rw [ttInf4, eval_lowerBInf4_cm1 hMA hF, eval_lowerAInf4_cm1 hMA hF]
  field_simp

/-- On the good set, `psiInf` of upper face `i` is the coordinate map `Ψ_i` on the non-top slots. -/
theorem psiInf_cm1 (hMA : IsMultiAffine R) (hF : cm1Form R c11 D) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (i : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    psiInf (polyFn R) a i v = a (cm1Psi i v) := by
  have hle := weight_insertNth_true_le i v hv
  unfold psiInf cm1Psi
  split_ifs with h1 h2
  · rfl
  · exact ttInf4_cm1 hMA hF ha _
  · omega

/-! ### Step 2: Lemma INF as a polynomial identity -/

/-- The slope polynomial `A = c₁₁ (X_b - X_c')` of the CM-1 class on upper face `i`. -/
def cm1A (c11 : MvPolynomial (Vertex 4) K) (i : Fin 5) : 𝓡 :=
  rename (cm1Psi i) c11 * (X (cm1Psi i bot4V) - X (cm1Psi i cm1C'))

/-- **Lemma INF in the CM-1 class, pointwise.** On the good set,
`D(Ψ_i) A(Ψ_j) = D(Ψ_j) A(Ψ_i)`. -/
theorem cm1_cross_eval [Infinite K] (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R))
    (hF : cm1Form R c11 D) {a : InitialData 4 K} (ha : InfGood (polyFn R) a) (i j : Fin 5) :
    eval a (rename (cm1Psi i) D) * eval a (cm1A c11 j) =
      eval a (rename (cm1Psi j) D) * eval a (cm1A c11 i) := by
  have h := psiInf_cross (multiAffine4_polyFn hMA) hc ha i j
  simp only [polyFn, hF.eval_update_top] at h
  have hcong : ∀ k : Fin 5, ∀ P ∈ supported K cm1Free,
      eval (psiInf (polyFn R) a k) P = eval a (rename (cm1Psi k) P) := fun k P hP ↦ by
    rw [eval_rename]
    exact eval_eq_of_mem_supported hP fun v hv ↦ psiInf_cm1 hMA hF ha k hv.2
  have hpt : ∀ k : Fin 5, ∀ v, v ≠ top4V → psiInf (polyFn R) a k v = a (cm1Psi k v) :=
    fun k v hv ↦ psiInf_cm1 hMA hF ha k hv
  rw [hcong i _ hF.c11_mem, hcong j _ hF.c11_mem, hcong i _ hF.D_mem, hcong j _ hF.D_mem,
    hpt i _ bot4V_ne_top4V', hpt j _ bot4V_ne_top4V', hpt i _ top4V_ne_cm1C'.symm,
    hpt j _ top4V_ne_cm1C'.symm, hpt i _ top4V_ne_cm1C.symm, hpt j _ top4V_ne_cm1C.symm,
    cm1Psi_cm1C i, cm1Psi_cm1C j] at h
  simp only [cm1A, map_mul, map_sub, eval_X]
  linear_combination h

/-- `lowerAInf4 m` is `c₁₁` on lower face `m`, as a polynomial. -/
theorem lowerAInf4_cm1 [Infinite K] (hMA : IsMultiAffine R) (hF : cm1Form R c11 D) (m : Fin 5) :
    lowerAInf4 (polyFn R) m = rename (cm1Lam m) c11 :=
  MvPolynomial.funext fun a ↦ eval_lowerAInf4_cm1 hMA hF a m

/-- **Lemma INF in the CM-1 class, polynomial form.** -/
theorem cm1_cross_poly [Infinite K] (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R))
    (hF : cm1Form R c11 D) (h11 : c11 ≠ 0) (i j : Fin 5) :
    rename (cm1Psi i) D * cm1A c11 j = rename (cm1Psi j) D * cm1A c11 i := by
  set H : 𝓡 := ∏ m, rename (cm1Lam m) c11
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦
    h11 ((rename_injective _ (cm1Lam_injective m)) (h0.trans (map_zero _).symm))
  have hmul : (rename (cm1Psi i) D * cm1A c11 j - rename (cm1Psi j) D * cm1A c11 i) * H = 0 := by
    refine MvPolynomial.funext fun a ↦ ?_
    rw [map_mul, map_zero]
    by_cases hz : eval a H = 0
    · rw [hz, mul_zero]
    · have ha : InfGood (polyFn R) a := fun m ↦ by
        rw [eval_lowerAInf4_cm1 hMA hF]
        intro h0
        apply hz
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ m) h0
      rw [map_sub, map_mul, map_mul, cm1_cross_eval hMA hc hF ha i j, sub_self, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hH)

/-! ### Step 3: separation of the bottom variables -/

/-- **`c₁₁(Ψ_i) D(Ψ_j) = 0` for `i ≠ j`.** -/
theorem cm1_c11_mul_D_eq_zero [Infinite K] (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R))
    (hF : cm1Form R c11 D) (h11 : c11 ≠ 0) {i j : Fin 5} (hij : i ≠ j) :
    rename (cm1Psi i) c11 * rename (cm1Psi j) D = 0 := by
  classical
  have h := congrArg (pderiv (cm1Psi i bot4V)) (cm1_cross_poly hMA hc hF h11 i j)
  have hfree : ∀ (k : Fin 5) (P : MvPolynomial (Vertex 4) K), P ∈ supported K cm1Free →
      pderiv (cm1Psi i bot4V) (rename (cm1Psi k) P) = 0 := fun k P hP ↦ by
    refine pderiv_rename_eq_zero fun v hv he ↦ ?_
    exact ((mem_supported.mp hP) hv).1 (cm1Psi_eq_bot_iff i k v he).2
  have hXj : pderiv (cm1Psi i bot4V) (X (cm1Psi j bot4V) : 𝓡) = 0 :=
    pderiv_X_of_ne fun he ↦ hij (cm1Psi_eq_bot_iff i j bot4V he.symm).1.symm
  have hXc : ∀ k : Fin 5, pderiv (cm1Psi i bot4V) (X (cm1Psi k cm1C') : 𝓡) = 0 := fun k ↦
    pderiv_X_of_ne fun he ↦ bot4V_ne_cm1C' (cm1Psi_eq_bot_iff i k cm1C' he.symm).2.symm
  simp only [cm1A, pderiv_mul, map_sub, pderiv_X_self, hfree i D hF.D_mem, hfree j D hF.D_mem,
    hfree i c11 hF.c11_mem, hfree j c11 hF.c11_mem, hXj, hXc] at h
  linear_combination -h

/-! ### Step 4: Theorem A (J-side) -/

/-- **Theorem A, `D ∈ J`.** -/
theorem cm1_D_mem_J [Infinite K] (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R))
    (hF : cm1Form R c11 D) (h11 : c11 ≠ 0) : D ∈ cm1J := by
  have h := cm1_c11_mul_D_eq_zero hMA hc hF h11 (i := 0) (j := 1) (by decide)
  have h0 : rename (cm1Psi 0) c11 ≠ 0 := fun h0 ↦
    h11 ((rename_injective _ cm1Psi_zero_injective) (h0.trans (map_zero _).symm))
  exact mem_cm1J_of_rename_psi1_eq_zero (supported_mono cm1Free_subset_nonTop hF.D_mem)
    ((mul_eq_zero.mp h).resolve_left h0)

/-- **Theorem A, `c₁₁ ∉ J` forces `D = 0`.** -/
theorem cm1_D_eq_zero_of_c11_notMem_J [Infinite K] (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R)) (hF : cm1Form R c11 D) (h11 : c11 ≠ 0)
    (hJ : c11 ∉ cm1J) : D = 0 := by
  have h := cm1_c11_mul_D_eq_zero hMA hc hF h11 (i := 1) (j := 0) (by decide)
  have h1 : rename (cm1Psi 1) c11 ≠ 0 := fun h1 ↦
    hJ (mem_cm1J_of_rename_psi1_eq_zero (supported_mono cm1Free_subset_nonTop hF.c11_mem) h1)
  have hD := (mul_eq_zero.mp h).resolve_left h1
  exact (rename_injective _ cm1Psi_zero_injective) (hD.trans (map_zero _).symm)

/-- **Corollary.** An irreducible multiaffine `Consistent5` polynomial in the CM-1 normal form
with `c₁₁ ∉ J` does not exist. -/
theorem cm1_not_irreducible_of_c11_notMem_J [Infinite K] (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R)) (hF : cm1Form R c11 D) (h11 : c11 ≠ 0)
    (hJ : c11 ∉ cm1J) : ¬ Irreducible R := by
  intro hirr
  have hD := cm1_D_eq_zero_of_c11_notMem_J hMA hc hF h11 hJ
  have hR : R = (c11 * (X bot4V - X cm1C')) * (X top4V - X cm1C) := by
    rw [hF.eq, hD, add_zero]
  have hnu : ∀ P : MvPolynomial (Vertex 4) K, eval 0 P = 0 → ¬ IsUnit P := fun P hP hu ↦ by
    have := (hu.map (eval (0 : Vertex 4 → K))).ne_zero
    exact this hP
  rw [hR] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact hnu _ (by simp) h
  · exact hnu _ (by simp) h


/-! ### LO-CM-0: the normal form from the bottom-top coefficients -/

section NormalForm

open IntegrableSystems.BHCC.GlobalO1Branch2

theorem mem_supported_cm1Free_of_degreeOf {P : MvPolynomial (Vertex 4) K}
    (hb : P.degreeOf bot4V = 0) (ht : P.degreeOf top4V = 0) : P ∈ supported K cm1Free := by
  rw [mem_supported]
  intro v hv
  have hv' := mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hv)
  exact ⟨fun h ↦ hv' (h ▸ hb), fun h ↦ hv' (h ▸ ht)⟩

theorem cm1C_mem_cm1Free : cm1C ∈ cm1Free := ⟨by decide, by decide⟩
theorem cm1C'_mem_cm1Free : cm1C' ∈ cm1Free := ⟨by decide, by decide⟩

/-- **LO-CM-0, normal form.** A multiaffine `R` whose bottom-top coefficients satisfy
`c₁₀ = -X_c c₁₁` and `c₀₁ = -X_c' c₁₁` (that is, `tt = X_c` and `tt^R = X_c'` as rational
functions where `c₁₁ ≠ 0`) is in the CM-1 normal form with `c₁₁ = botTopC11 R` and
`D = c₀₀ - X_c X_c' c₁₁`. -/
theorem cm1Form_of_botTop (hMA : IsMultiAffine R)
    (htt : botTopC10 R = -(X cm1C * botTopC11 R))
    (httR : botTopC01 R = -(X cm1C' * botTopC11 R)) :
    cm1Form R (botTopC11 R) (botTopC00 R - X cm1C * X cm1C' * botTopC11 R) := by
  have h11 := mem_supported_cm1Free_of_degreeOf (botTopC11_deg_bot_top hMA).1
    (botTopC11_deg_bot_top hMA).2
  have h00 := mem_supported_cm1Free_of_degreeOf (botTopC00_deg_bot_top R).1
    (botTopC00_deg_bot_top R).2
  refine ⟨?_, h11, ?_⟩
  · have hR : R = killVarBT top4V R + X top4V * pderiv top4V R :=
      eq_killVarBT_add_X_mul_pderiv (hMA top4V)
    rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA, htt, httR] at hR
    exact hR.trans (by ring)
  · exact Subalgebra.sub_mem _ h00 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.mpr cm1C_mem_cm1Free) (X_mem_supported.mpr cm1C'_mem_cm1Free)) h11)

private theorem degreeOf_X_mul_free {P : MvPolynomial (Vertex 4) K} (hP : P ≠ 0) {w : Vertex 4}
    (h : (-(X w * P)).degreeOf w ≤ 1) : P.degreeOf w = 0 := by
  classical
  have hneg : (-(X w * P)).degreeOf w = (X w * P).degreeOf w := by
    simp only [degreeOf_def, degrees_neg]
  rw [hneg, degreeOf_mul_eq (X_ne_zero w) hP, degreeOf_X] at h
  simp at h
  omega

/-- **LO-CM-0, the stronger variable exclusion.** In the setting of `cm1Form_of_botTop`, with
`c₁₁ ≠ 0`, multiaffinity forces `c₁₁` to be free of `X_c` and `X_c'` as well. -/
theorem botTopC11_free_cm1C (hMA : IsMultiAffine R)
    (htt : botTopC10 R = -(X cm1C * botTopC11 R))
    (httR : botTopC01 R = -(X cm1C' * botTopC11 R)) (h11 : botTopC11 R ≠ 0) :
    (botTopC11 R).degreeOf cm1C = 0 ∧ (botTopC11 R).degreeOf cm1C' = 0 := by
  constructor
  · refine degreeOf_X_mul_free h11 ?_
    rw [← htt]
    exact (pderiv_degreeOf_le_bt _ _ _).trans
      ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _))
  · refine degreeOf_X_mul_free h11 ?_
    rw [← httR]
    exact (GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans
      ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))

/-- The top derivative of a CM-1 normal form: `∂_t R = c₁₁ (X_b - X_c')`. -/
theorem cm1Form.pderiv_top (hF : cm1Form R c11 D) :
    pderiv top4V R = c11 * (X bot4V - X cm1C') := by
  classical
  have hfree : ∀ P ∈ supported K cm1Free, pderiv top4V P = 0 := fun P hP ↦
    pderiv_eq_zero_of_notMem_vars fun h ↦ ((mem_supported.mp hP) (Finset.mem_coe.mpr h)).2 rfl
  have hb : pderiv top4V (X bot4V : MvPolynomial (Vertex 4) K) = 0 :=
    pderiv_X_of_ne bot4V_ne_top4V'.symm
  have hc' : pderiv top4V (X cm1C' : MvPolynomial (Vertex 4) K) = 0 :=
    pderiv_X_of_ne top4V_ne_cm1C'
  have hc : pderiv top4V (X cm1C : MvPolynomial (Vertex 4) K) = 0 :=
    pderiv_X_of_ne top4V_ne_cm1C
  rw [hF.eq]
  simp only [pderiv_mul, map_add, map_sub, hfree _ hF.c11_mem, hfree _ hF.D_mem,
    pderiv_X_self, hb, hc', hc]
  ring

/-- **LO-CM-0, irreducibility (the direction used).** An irreducible member of the CM-1 normal
form with `c₁₁ ≠ 0` has `D ≠ 0`, and `c₁₁` and `D` have no common nonunit factor. -/
theorem cm1Form.irreducible_imp (hF : cm1Form R c11 D) (h11 : c11 ≠ 0) (hirr : Irreducible R) :
    D ≠ 0 ∧ ∀ g, g ∣ c11 → g ∣ D → IsUnit g := by
  classical
  have hnu : ∀ P : MvPolynomial (Vertex 4) K, eval 0 P = 0 → ¬ IsUnit P := fun P hP hu ↦
    (hu.map (eval (0 : Vertex 4 → K))).ne_zero hP
  refine ⟨fun hD ↦ ?_, fun g hgc hgD ↦ ?_⟩
  · have hR : R = (c11 * (X bot4V - X cm1C')) * (X top4V - X cm1C) := by
      rw [hF.eq, hD, add_zero]
    rw [hR] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · exact hnu _ (by simp) h
    · exact hnu _ (by simp) h
  · obtain ⟨k, hk⟩ : g ∣ R := by
      rw [hF.eq]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hgc _) _) hgD
    rcases hirr.isUnit_or_isUnit hk with h | hku
    · exact h
    · exfalso
      -- `R ∣ c₁₁`: compare the degrees in `X_t`.
      obtain ⟨m, hm⟩ := hgc
      have hRc : c11 = R * (↑hku.unit⁻¹ * m) := by
        have h1 : k * ↑hku.unit⁻¹ = 1 := hku.mul_val_inv
        rw [hm, hk]
        calc g * m = g * (k * ↑hku.unit⁻¹) * m := by rw [h1, mul_one]
          _ = g * k * (↑hku.unit⁻¹ * m) := by ring
      have hn : (↑hku.unit⁻¹ * m : MvPolynomial (Vertex 4) K) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hRc
        exact h11 hRc
      have hdeg := degreeOf_mul_eq (n := top4V) hirr.ne_zero hn
      rw [← hRc, degreeOf_eq_zero_of_mem_supported hF.c11_mem (fun h ↦ h.2 rfl)] at hdeg
      have hRt : R.degreeOf top4V = 0 := by omega
      have hp : pderiv top4V R = 0 :=
        pderiv_eq_zero_of_notMem_vars fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hRt
      rw [hF.pderiv_top] at hp
      exact mul_ne_zero h11 (sub_ne_zero.mpr fun h ↦ bot4V_ne_cm1C' (X_injective h)) hp

end NormalForm

/-! ### LO-CM-5: the DPV fields on the layered plane -/

section Layered

open IntegrableSystems.BHCC.GlobalO1

/-- The layered substitution `X_v ↦ x_{|v|}` followed by `x₀ ↦ p`, `x₄ ↦ q`. -/
private def cm1Lay (p q : K) : MvPolynomial (Vertex 4) K →+* MvPolynomial (Fin 3) K :=
  (eval₂Hom C (embedMid p q)).comp (rename weightFin5).toRingHom

private theorem cm1Lay_apply (p q : K) (P : MvPolynomial (Vertex 4) K) :
    cm1Lay p q P = eval₂ C (embedMid p q) (layerPoly P) := rfl

private theorem embedMid_mid (p q : K) (i : Fin 5) (h0 : i ≠ 0) (h4 : i ≠ 4) :
    embedMid p q i = embedMid (0 : K) 0 i := by
  fin_cases i <;> simp_all [embedMid]

private theorem cm1Lay_free (p q : K) {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K cm1Free) : cm1Lay p q P = allDegDelta P := by
  rw [allDegDelta, ← cm1Lay_apply]
  rw [mem_supported] at hP
  refine hom_congr_vars (by ext; simp [cm1Lay]) (fun v hv _ ↦ ?_) rfl
  have hv' := hP (Finset.mem_coe.mpr hv)
  simp only [cm1Lay, RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    rename_X, coe_eval₂Hom, eval₂_X]
  exact embedMid_mid p q _ (fun h ↦ hv'.1 ((weightFin5_eq_zero_iff v).mp h))
    (fun h ↦ hv'.2 ((weightFin5_eq_four_iff v).mp h))

private theorem cm1Lay_R (hF : cm1Form R c11 D) (p q : K) :
    cm1Lay p q R = allDegDelta c11 * (C p - X 0) * (C q - X 2) + allDegDelta D := by
  have hc : weightFin5 cm1C = 3 := by decide
  have hc' : weightFin5 cm1C' = 1 := by decide
  rw [hF.eq]
  simp only [map_add, map_mul, map_sub, cm1Lay_free p q hF.c11_mem, cm1Lay_free p q hF.D_mem]
  simp only [cm1Lay, RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    rename_X, coe_eval₂Hom, eval₂_X, hc, hc', weightFin5_bot4V]
  have ht : weightFin5 top4V = 4 := (weightFin5_eq_four_iff _).mpr rfl
  rw [ht]
  rfl

/-- In the CM-1 normal form, `α = c₁₁` on the layered plane. -/
theorem cm1_allDegAlpha (hF : cm1Form R c11 D) : allDegAlpha R = allDegDelta c11 := by
  have hφ : ∀ p q : K, eval₂ C (embedMid p q) (layerPoly R) =
      allDegDelta c11 * (C p - X 0) * (C q - X 2) + allDegDelta D := cm1Lay_R hF
  rw [allDegAlpha, show allDegDelta R = eval₂ C (embedMid 0 0) (layerPoly R) from rfl,
    hφ, hφ, hφ, hφ]
  simp only [map_one, map_zero]
  ring

/-- In the CM-1 normal form, the layer discriminant is `Δ = c₁₁ · D` on the layered plane. -/
theorem cm1_allDegDisc (hF : cm1Form R c11 D) :
    allDegDisc R = allDegDelta c11 * allDegDelta D := by
  have hφ : ∀ p q : K, eval₂ C (embedMid p q) (layerPoly R) =
      allDegDelta c11 * (C p - X 0) * (C q - X 2) + allDegDelta D := cm1Lay_R hF
  rw [allDegDisc, allDegAlpha, allDegBeta, allDegGamma,
    show allDegDelta R = eval₂ C (embedMid 0 0) (layerPoly R) from rfl, hφ, hφ, hφ, hφ]
  simp only [map_one, map_zero]
  ring

/-- **LO-CM-5.** If `Δ = 0` and `α ≠ 0` (the DPV fields `hΔ`, `hα`), then `D` vanishes on the
layered plane. -/
theorem cm1_layered_D_eq_zero (hF : cm1Form R c11 D) (hΔ : allDegDisc R = 0)
    (hα : allDegAlpha R ≠ 0) : allDegDelta D = 0 := by
  rw [cm1_allDegDisc hF] at hΔ
  rw [cm1_allDegAlpha hF] at hα
  exact (mul_eq_zero.mp hΔ).resolve_left hα

/-- **LO-CM-5 for DPV data**, in either orientation: if `Q` or `complementPoly Q` is in the CM-1
normal form, its `D` vanishes on the layered plane. -/
theorem dpv_cm1_layered_D_eq_zero [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) (hF : cm1Form Q c11 D ∨ cm1Form (complementPoly Q) c11 D) :
    allDegDelta D = 0 := by
  rcases hF with hF | hF
  · exact cm1_layered_D_eq_zero hF h.hΔ h.hα
  · refine cm1_layered_D_eq_zero hF ?_ ?_
    · rw [allDegDisc_complementPoly, h.hΔ, map_zero]
    · rw [allDegAlpha_complementPoly]
      exact fun h0 ↦ h.hα ((rename_injective _ (Fin.rev_injective)) (h0.trans (map_zero _).symm))

end Layered

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
