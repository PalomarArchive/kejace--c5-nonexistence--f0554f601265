/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell123Inf
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3CMRigidity

/-!
# Copy classes: Theorem K and Corollary SH (LO-CC1, LO-CC2, LO-CC4)

This file formalizes Theorem K and Corollary SH of the round
`docs/research/rounds/20261206-O1-copy-core-thmK/` (objectives LO-CC1, LO-CC2 and LO-CC4 of
`scripts/cas/o1-copy-core/results/LEAN-OBJECTIVES.md`). Corollary SH follows the direct
leading-order argument of draft 2 (no complement, no hyperplane `H_i`).

## Theorem K (top-constant copy class)

`copyClassTop R c11 e f β κ`: `R = c11 (X_b - β)(X_t - κ) + e (X_b - β) + f (X_t - κ)` with
`c11, e, f, β` free of `X_t` and `κ ∈ K`. For multiaffine `R` with `Consistent5 (polyFn R)`
over an infinite field, every good `a` (`InfGood`) with `Ψ_i(a)_b = β(Ψ_i(a))` (that is,
`a(e_i) = β(Ψ_i(a))`, `psiInf_bot_cc`) satisfies, for every `j`,

    f(Ψ_i) · (Ψ_j(a)_b - β(Ψ_j)) · e(Ψ_j) = 0                    (copyClassTop.thmK)

Proof: pointwise from `psiInf_cross_poly`; on face `i` the bottom slot equals `β`, so
`B(Ψ_i) = -κ f(Ψ_i)` and `A(Ψ_i) = f(Ψ_i)`, while `B(Ψ_j) + κ A(Ψ_j) = e(Ψ_j)(Ψ_j(a)_b - β(Ψ_j))`.

LO-CC2: if `e = 0` or `f = 0` the member is a product with a proper factor; for `β` free of `X_b`
and `X_t`, an irreducible member with full support has `e ≠ 0` and `f ≠ 0`
(`copyClassTop.e_ne_zero`, `copyClassTop.f_ne_zero`). The nondegeneracy `ND_K` is kept as the
explicit Prop `CopyClassND`; `copyClassTop.false_of_nd` is Theorem K with `ND_K`.

## The ring-generic Lemma INF (`infSeries_cross`)

Both SH routes of the round need Lemma INF at a non-`K`-point. `infSeries_cross` gives it along
any formal path `a : InitialVertex 4 → K⟦X⟧` of initial data whose lower slopes at infinity
`lowerAInf4 m` have nonzero constant coefficient: the profiles `infUpSer` (the data at the slots
of weight below four, `-c10 / c11` of the lower face at the weight-four slots, `0` at the top)
satisfy `B(Ψ_i) A(Ψ_j) = B(Ψ_j) A(Ψ_i)` in `K⟦X⟧`. It is the at-infinity analogue of
`poleSeries_cross` (`World2N1N1PoleSeries`, with `r = 0`), and its proof follows that module.

## Corollary SH

For pins `p ≠ s` of weight one or two, `l = X_p - X_s`, and `U, ρ, σ, h` supported on the
fourteen middle vertices with `U(0), ρ(0), σ(0) ≠ 0` and `h(0) = 0`, the multiaffine polynomial
`R = (X_b U + l ρ)(X_t - h) + X_b l σ` is not `Consistent5` (`not_consistent5_sh`). This
covers every member of the `param_shg` SH shape (`scripts/cas/o1-r2-sing/param_shg.py`: weight-one
pins, constant terms `1`, `h` linear without constant term).

Proof (draft 2, §3): along the ray `a = λ δ`, every slot of `Ψ_k` lies in `λ K⟦λ⟧`
(`c10 = -U h + l σ` vanishes at `0`, `c11 = U` does not), `A(Ψ_k) = λ α_k` and `B(Ψ_k) = λ² β_k`
with `α_k(0) = u0 b_k + r0 l_k` and `β_k(0) = -α_k(0) h_k + s0 b_k l_k`. The cross identity
divided by `λ³` gives, at `λ = 0`, `G_ij = s0 (b_i l_i α_j(0) - b_j l_j α_i(0)) = 0`
(`sh_leading_cross`). An explicit `δ` with `α_i(0) = 0`, `b_i l_i ≠ 0`, `α_j(0) = 1` contradicts it.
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

local notation "𝓡" => MvPolynomial (InitialVertex 4) K

/-! ### Vertices -/

/-- The weight-one vertex `e_i` of the 5-cube, as an initial vertex. -/
def ccE (i : Fin 5) : InitialVertex 4 :=
  ⟨Fin.insertNth i true bot4V, by revert i; decide⟩

/-- The bottom slot of `Ψ_i(a)` is `a(e_i)`. -/
theorem psiInf_bot_cc (Q : (Vertex 4 → K) → K) (a : InitialData 4 K) (i : Fin 5) :
    psiInf Q a i bot4V = a (ccE i) := by
  have h : Cube.weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := (ccE i).2
  unfold psiInf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-! ### Theorem K (LO-CC1) -/

/-- The top-constant copy class `K_{β,κ}`:
`R = c11 (X_b - β)(X_t - κ) + e (X_b - β) + f (X_t - κ)` with `c11, e, f, β` free of `X_t`.
The coefficients may involve `X_b`. -/
structure copyClassTop (R c11 e f β : MvPolynomial (Vertex 4) K) (κ : K) : Prop where
  eq : R = c11 * (X bot4V - β) * (X top4V - C κ) + e * (X bot4V - β) + f * (X top4V - C κ)
  c11_mem : c11 ∈ supported K nonTop4
  e_mem : e ∈ supported K nonTop4
  f_mem : f ∈ supported K nonTop4
  β_mem : β ∈ supported K nonTop4

variable {R c11 e f β : MvPolynomial (Vertex 4) K} {κ : K}

/-- Evaluation of a member of the class with any top value. -/
theorem copyClassTop.eval_update_top (hF : copyClassTop R c11 e f β κ) (y : Vertex 4 → K)
    (c : K) :
    eval (update y top4V c) R =
      eval y c11 * (y bot4V - eval y β) * (c - κ) + eval y e * (y bot4V - eval y β) +
        eval y f * (c - κ) := by
  rw [hF.eq]
  simp only [map_add, map_mul, map_sub, eval_X, eval_C, update_self,
    update_of_ne bot4V_ne_top4V', eval_update_top_of_mem_supported hF.c11_mem,
    eval_update_top_of_mem_supported hF.e_mem, eval_update_top_of_mem_supported hF.f_mem,
    eval_update_top_of_mem_supported hF.β_mem]

/-- **Theorem K (LO-CC1).** Over an infinite field, let `R` be multiaffine, `Consistent5`, and
in the top-constant copy class `K_{β,κ}`. For good initial data `a` whose face `i` has bottom
slot `β(Ψ_i(a))`, every face `j` satisfies `f(Ψ_i) (Ψ_j(a)_b - β(Ψ_j)) e(Ψ_j) = 0`. -/
theorem copyClassTop.thmK [Infinite K] (hF : copyClassTop R c11 e f β κ)
    (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R)) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (i j : Fin 5)
    (hHi : psiInf (polyFn R) a i bot4V = eval (psiInf (polyFn R) a i) β) :
    eval (psiInf (polyFn R) a i) f *
        (psiInf (polyFn R) a j bot4V - eval (psiInf (polyFn R) a j) β) *
          eval (psiInf (polyFn R) a j) e = 0 := by
  have hx := psiInf_cross_poly hMA hc ha i j
  set yi := psiInf (polyFn R) a i
  set yj := psiInf (polyFn R) a j
  have Fi (c : K) := (eval_update_top_multiAffine hMA yi c).symm.trans (hF.eval_update_top yi c)
  have Fj (c : K) := (eval_update_top_multiAffine hMA yj c).symm.trans (hF.eval_update_top yj c)
  have i0 := Fi 0
  have i1 := Fi 1
  have jk := Fj κ
  rw [hHi] at i0 i1
  linear_combination -(eval yi f) * jk - eval yj (killVarBT top4V R) * (i1 - i0) +
    eval yj (pderiv top4V R) * i0 - hx

/-- Theorem K with the hypothesis stated on the initial data: `a(e_i) = β(Ψ_i(a))`, conclusion
`f(Ψ_i) (a(e_j) - β(Ψ_j)) e(Ψ_j) = 0`. -/
theorem copyClassTop.thmK' [Infinite K] (hF : copyClassTop R c11 e f β κ)
    (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R)) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (i j : Fin 5)
    (hHi : a (ccE i) = eval (psiInf (polyFn R) a i) β) :
    eval (psiInf (polyFn R) a i) f * (a (ccE j) - eval (psiInf (polyFn R) a j) β) *
      eval (psiInf (polyFn R) a j) e = 0 := by
  have h := hF.thmK hMA hc ha i j (by rw [psiInf_bot_cc]; exact hHi)
  rwa [psiInf_bot_cc] at h

/-- The nondegeneracy `ND_K` of the round: some good datum on `H_i` where the three factors of
Theorem K are nonzero at a face `j`. Kept as an explicit Prop, in the style of `InfFaceDominant`. -/
def CopyClassND (R e f β : MvPolynomial (Vertex 4) K) : Prop :=
  ∃ (i j : Fin 5) (a : InitialData 4 K), InfGood (polyFn R) a ∧
    a (ccE i) = eval (psiInf (polyFn R) a i) β ∧
    eval (psiInf (polyFn R) a i) f * (a (ccE j) - eval (psiInf (polyFn R) a j) β) *
      eval (psiInf (polyFn R) a j) e ≠ 0

/-- **LO-CC2, exclusion form.** A multiaffine member of `K_{β,κ}` with `ND_K` is not
`Consistent5`. -/
theorem copyClassTop.false_of_nd [Infinite K] (hF : copyClassTop R c11 e f β κ)
    (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R)) (hND : CopyClassND R e f β) : False := by
  obtain ⟨i, j, a, ha, hHi, hne⟩ := hND
  exact hne (hF.thmK' hMA hc ha i j hHi)

/-! ### LO-CC2: `e = 0` or `f = 0` gives a proper factor -/

/-- The middle vertices (neither bottom nor top). -/
def ccMid : Set (Vertex 4) := {v | v ≠ bot4V ∧ v ≠ top4V}

private theorem cc_isUnit_iff {P : MvPolynomial (Vertex 4) K} (hP : IsUnit P) :
    ∃ r : K, P = C r := by
  obtain ⟨r, -, h⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hP
  exact ⟨r, h⟩

/-- If `e = 0`, an irreducible member is a unit multiple of `X_t - κ`, so it misses `X_b`. -/
theorem copyClassTop.e_ne_zero (hF : copyClassTop R c11 e f β κ) (hirr : Irreducible R)
    (hfull : FullSupport R) : e ≠ 0 := by
  intro he
  have hR : R = (X top4V - C κ) * (c11 * (X bot4V - β) + f) := by
    rw [hF.eq, he]; ring
  rcases hirr.isUnit_or_isUnit hR with h | h
  · obtain ⟨r, hr⟩ := cc_isUnit_iff h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ κ)) hr
    have h1 := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ κ + 1)) hr
    simp only [map_sub, eval_X, eval_C] at h0 h1
    have : (1 : K) = 0 := by linear_combination h1 - h0
    exact one_ne_zero this
  · obtain ⟨r, hr⟩ := cc_isUnit_iff h
    have hmem : R ∈ supported K {top4V} := by
      rw [hR, hr]
      exact Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (X_mem_supported.mpr rfl)
        (Subalgebra.algebraMap_mem _ κ)) (Subalgebra.algebraMap_mem _ r)
    exact (mem_vars_iff_degreeOf_ne_zero.mp (hfull bot4V))
      (degreeOf_eq_zero_of_mem_supported hmem bot4V_ne_top4V')

/-- If `f = 0` and `β` is free of `X_b` and `X_t`, an irreducible member is a unit multiple of
`X_b - β`, so it misses `X_t`. -/
theorem copyClassTop.f_ne_zero (hF : copyClassTop R c11 e f β κ) (hβ : β ∈ supported K ccMid)
    (hirr : Irreducible R) (hfull : FullSupport R) : f ≠ 0 := by
  intro hf
  have hR : R = (X bot4V - β) * (c11 * (X top4V - C κ) + e) := by
    rw [hF.eq, hf]; ring
  rcases hirr.isUnit_or_isUnit hR with h | h
  · obtain ⟨r, hr⟩ := cc_isUnit_iff h
    have hβ01 : eval (update (0 : Vertex 4 → K) bot4V 1) β = eval 0 β :=
      eval_eq_of_mem_supported hβ fun v hv ↦ update_of_ne hv.1 _ _
    have h0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hr
    have h1 := congrArg (MvPolynomial.eval (update (0 : Vertex 4 → K) bot4V 1)) hr
    simp only [map_sub, eval_X, eval_C, update_self, hβ01] at h0 h1
    have : (1 : K) = 0 := by
      have h00 : (0 : Vertex 4 → K) bot4V = 0 := rfl
      rw [h00] at h0
      linear_combination h1 - h0
    exact one_ne_zero this
  · obtain ⟨r, hr⟩ := cc_isUnit_iff h
    have hmem : R ∈ supported K (insert bot4V ccMid) := by
      rw [hR, hr]
      exact Subalgebra.mul_mem _ (Subalgebra.sub_mem _
        (X_mem_supported.mpr (Set.mem_insert _ _)) (supported_mono (Set.subset_insert _ _) hβ))
        (Subalgebra.algebraMap_mem _ r)
    refine (mem_vars_iff_degreeOf_ne_zero.mp (hfull top4V))
      (degreeOf_eq_zero_of_mem_supported hmem ?_)
    rintro (h | h)
    · exact bot4V_ne_top4V' h.symm
    · exact h.2 rfl

/-! ### The ring-generic Lemma INF along a formal path -/

section Series

private theorem cc_map_homog4 {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c : K, φ (algebraMap K A c) = algebraMap K B c)
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → A) :
    φ (homog4 Q n d) = homog4 Q (fun v ↦ φ (n v)) (fun v ↦ φ (d v)) := by
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, hφ]

private theorem cc_eval₂Hom_algebraMap {σ : Type*} (g : σ → PowerSeries K) (c : K) :
    eval₂Hom (PowerSeries.C) g (algebraMap K (MvPolynomial σ K) c) =
      algebraMap K (PowerSeries K) c := by
  rw [MvPolynomial.algebraMap_eq, coe_eval₂Hom, eval₂_C]
  rfl

private theorem cc_homog4_X_one [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    homog4 (polyFn P) (X : Vertex 4 → MvPolynomial (Vertex 4) K) 1 = P := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_homog4]
  simp only [eval_X, Pi.one_apply, map_one]
  exact homog4_one (multiAffine4_polyFn hMA) z

private theorem cc_homog4_X_top [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    homog4 (polyFn P) (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 1)
      (update 1 top4V 0) = pderiv top4V P := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_homog4]
  have hn : (fun v ↦ eval z (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 1 v)) =
      update z top4V 1 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have hd : (fun v ↦ eval z (update (1 : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 v)) =
      update (1 : Vertex 4 → K) top4V 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have h1 : update (1 : Vertex 4 → K) top4V 1 = 1 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  have hQ := multiAffine4_polyFn hMA
  rw [hn, hd, homog4_update_top, h1, homog4_one hQ, homog4_one hQ]
  have hlin := eval_update_of_degreeOf_le_one (hMA top4V) z 1
  simp only [polyFn]
  linear_combination hlin

private theorem cc_eval₂_eq_homog4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (g : Vertex 4 → PowerSeries K) :
    eval₂ PowerSeries.C g P = homog4 (polyFn P) g 1 := by
  have h := congrArg (eval₂Hom (PowerSeries.C) g) (cc_homog4_X_one hMA)
  rw [cc_map_homog4 _ (cc_eval₂Hom_algebraMap g)] at h
  rw [← coe_eval₂Hom, ← h]
  simp only [coe_eval₂Hom, eval₂_X, Pi.one_apply, eval₂_one]
  rfl

private theorem cc_eval₂_pderiv_eq_homog4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (g : Vertex 4 → PowerSeries K) :
    eval₂ PowerSeries.C g (pderiv top4V P) =
      homog4 (polyFn P) (update g top4V 1) (update 1 top4V 0) := by
  have h := congrArg (eval₂Hom (PowerSeries.C) g) (cc_homog4_X_top hMA)
  rw [cc_map_homog4 _ (cc_eval₂Hom_algebraMap g)] at h
  rw [← coe_eval₂Hom, ← h]
  congr 1
  · funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  · funext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]

/-- The profile of upper face `i` along a formal path `a` of initial data, with the lower tops
at infinity: `a` at the slots of 5-cube weight below four, `-c10 / c11` of lower face `m`
(`-lowerBInf4 m · (lowerAInf4 m)⁻¹` evaluated at `a`) at the slot missing `m`, `0` at the top. -/
def infUpSer (Q : (Vertex 4 → K) → K) (a : InitialVertex 4 → PowerSeries K) (i : Fin 5)
    (v : Vertex 4) : PowerSeries K :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then a ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    -eval₂ PowerSeries.C a (lowerBInf4 Q (missCoord (Fin.insertNth i true v))) *
      (eval₂ PowerSeries.C a (lowerAInf4 Q (missCoord (Fin.insertNth i true v))))⁻¹
  else 0

private theorem cc_weight_top (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V : Vertex 5) = 5 := by
  revert k; decide

/-- **Lemma INF along a formal path (ring-generic).** For multiaffine `P` with
`Consistent5 (polyFn P)` over an infinite field, and a formal path `a` of initial data whose
lower slopes at infinity have nonzero constant coefficient, the profiles `infUpSer` satisfy
`B(Ψ_i) A(Ψ_l) = B(Ψ_l) A(Ψ_i)` in `K⟦X⟧` (`B = killVarBT top4V P`, `A = ∂_top P`). -/
theorem infSeries_cross [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hc : Consistent5 (polyFn P)) (a : InitialVertex 4 → PowerSeries K)
    (hq : ∀ m, PowerSeries.constantCoeff (eval₂ PowerSeries.C a (lowerAInf4 (polyFn P) m)) ≠ 0)
    (i l : Fin 5) :
    eval₂ PowerSeries.C (infUpSer (polyFn P) a i) (killVarBT top4V P) *
        eval₂ PowerSeries.C (infUpSer (polyFn P) a l) (pderiv top4V P) =
      eval₂ PowerSeries.C (infUpSer (polyFn P) a l) (killVarBT top4V P) *
        eval₂ PowerSeries.C (infUpSer (polyFn P) a i) (pderiv top4V P) := by
  classical
  have h := congrArg (eval₂ PowerSeries.C a)
    (upperInf_cross_of_consistent5 (multiAffine4_polyFn hMA) hc i l)
  set Q := polyFn P
  set ψ := eval₂Hom (PowerSeries.C) a with hψ
  have hψa : ∀ p, ψ p = eval₂ PowerSeries.C a p := fun _ ↦ rfl
  let qA (m : Fin 5) : PowerSeries K := eval₂ PowerSeries.C a (lowerAInf4 Q m)
  let qB (m : Fin 5) : PowerSeries K := eval₂ PowerSeries.C a (lowerBInf4 Q m)
  let c (k : Fin 5) (v : Vertex 4) : PowerSeries K :=
    if Cube.weight (Fin.insertNth k true v) = 4 then qA (missCoord (Fin.insertNth k true v))
    else 1
  have hc_top (k : Fin 5) : c k top4V = 1 := by
    simp [c, cc_weight_top k]
  have hf_top (k : Fin 5) : infUpSer Q a k top4V = 0 := by
    simp [infUpSer, cc_weight_top k]
  have hqA_ne (m : Fin 5) : qA m ≠ 0 := fun h ↦ hq m (by
    rw [show eval₂ PowerSeries.C a (lowerAInf4 Q m) = 0 from h, map_zero])
  have hc_ne (k : Fin 5) : (∏ v, c k v) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    dsimp only [c]
    split_ifs
    · exact hqA_ne _
    · exact one_ne_zero
  have hN (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) (v : Vertex 4) (hv : v ≠ top4V) :
      ψ (upperNInf4 Q cc k v) = c k v * infUpSer Q a k v := by
    rw [hψa]
    simp only [upperNInf4, c, infUpSer]
    rcases weight_cases (Fin.insertNth k true v) with h | h | h
    · have h4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := by omega
      simp only [h, ↓reduceDIte, h4, ↓reduceIte, eval₂_X, one_mul]
    · simp only [h, lt_irrefl, ↓reduceDIte, ↓reduceIte, eval₂_neg]
      have hinv := PowerSeries.mul_inv_cancel (qA (missCoord (Fin.insertNth k true v))) (hq _)
      linear_combination qB (missCoord (Fin.insertNth k true v)) * hinv
    · exact absurd ((insertNth_eq_top5_iff k true v).mp h).2 hv
  have hD (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) (v : Vertex 4) (hv : v ≠ top4V) :
      ψ (upperDInf4 Q cc k v) = c k v := by
    rw [hψa]
    simp only [upperDInf4, c]
    rcases weight_cases (Fin.insertNth k true v) with h | h | h
    · have h4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := by omega
      simp only [h, ↓reduceIte, h4, eval₂_one]
    · simp only [h, lt_irrefl, ↓reduceIte]
      rfl
    · exact absurd ((insertNth_eq_top5_iff k true v).mp h).2 hv
  have hupN_top (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) :
      upperNInf4 Q cc k top4V = cc := by
    simp [upperNInf4, cc_weight_top k]
  have hupD_top (k : Fin 5) (cc : MvPolynomial (InitialVertex 4) K) :
      upperDInf4 Q cc k top4V = cc := by
    simp [upperDInf4, cc_weight_top k]
  have hφ : ∀ x : K, ψ (algebraMap K _ x) = algebraMap K (PowerSeries K) x :=
    cc_eval₂Hom_algebraMap a
  have hub (k : Fin 5) :
      eval₂ PowerSeries.C a (upperBInf4 Q k) =
        (∏ v, c k v) * eval₂ PowerSeries.C (infUpSer Q a k) P := by
    rw [← hψa, upperBInf4, cc_map_homog4 ψ hφ]
    have h1 : (fun v ↦ ψ (upperNInf4 Q 0 k v)) = fun v ↦ c k v * infUpSer Q a k v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupN_top, map_zero, hc_top, hf_top, mul_zero]
      · exact hN k 0 v hv
    have h2 : (fun v ↦ ψ (upperDInf4 Q 1 k v)) =
        fun v ↦ c k v * (1 : Vertex 4 → PowerSeries K) v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupD_top, map_one, hc_top, Pi.one_apply, mul_one]
      · rw [hD k 1 v hv, Pi.one_apply, mul_one]
    rw [h1, h2, homog4_mul, cc_eval₂_eq_homog4 hMA]
  have hua (k : Fin 5) :
      eval₂ PowerSeries.C a (upperAInf4 Q k) =
        (∏ v, c k v) * eval₂ PowerSeries.C (infUpSer Q a k) (pderiv top4V P) := by
    rw [← hψa, upperAInf4, cc_map_homog4 ψ hφ]
    have h1 : (fun v ↦ ψ (upperNInf4 Q 1 k v)) =
        fun v ↦ c k v * update (infUpSer Q a k) top4V 1 v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupN_top, map_one, hc_top, update_self, mul_one]
      · rw [hN k 1 v hv, update_of_ne hv]
    have h2 : (fun v ↦ ψ (upperDInf4 Q 0 k v)) =
        fun v ↦ c k v * update (1 : Vertex 4 → PowerSeries K) top4V 0 v := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [hupD_top, map_zero, hc_top, update_self, mul_zero]
      · rw [hD k 0 v hv, update_of_ne hv, Pi.one_apply, mul_one]
    rw [h1, h2, homog4_mul, cc_eval₂_pderiv_eq_homog4 hMA]
  have hkill (k : Fin 5) :
      eval₂ PowerSeries.C (infUpSer Q a k) (killVarBT top4V P) =
        eval₂ PowerSeries.C (infUpSer Q a k) P := by
    rw [eval₂_killVarBT]
    congr 1
    rw [update_eq_self_iff, hf_top]
  simp only [eval₂_mul, hub, hua] at h
  rw [hkill, hkill]
  have hfac : (∏ v, c i v) * (∏ v, c l v) *
      (eval₂ PowerSeries.C (infUpSer Q a i) P *
          eval₂ PowerSeries.C (infUpSer Q a l) (pderiv top4V P) -
        eval₂ PowerSeries.C (infUpSer Q a l) P *
          eval₂ PowerSeries.C (infUpSer Q a i) (pderiv top4V P)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hc_ne i) (hc_ne l)))

end Series

/-! ### Corollary SH (LO-CC4) -/

section SH

/-- The constant coefficient of an evaluation at a profile with zero constant coefficients is
the constant coefficient of the polynomial. -/
theorem constantCoeff_eval₂_of_constantCoeff_eq_zero {σ : Type*} (y : σ → PowerSeries K)
    (hy : ∀ v, PowerSeries.constantCoeff (y v) = 0) (P : MvPolynomial σ K) :
    PowerSeries.constantCoeff (eval₂ PowerSeries.C y P) = MvPolynomial.constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [PowerSeries.constantCoeff_C]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, hy v, mul_zero, constantCoeff_X]

private theorem cc_pderiv_eq_zero {s : Set (Vertex 4)} {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K s) {v : Vertex 4} (hv : v ∉ s) : pderiv v P = 0 := by
  have h0 : P.degreeOf v = 0 := degreeOf_eq_zero_of_mem_supported hP hv
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd0 : d v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hd).trans (le_of_eq h0))
  rw [pderiv_monomial, hd0, Nat.cast_zero, mul_zero, monomial_zero]

/-- **The leading-order cross identity of the SH shape.** In `K⟦λ⟧`, let the bottom slots be
`λ b_k`, the pin differences `λ l_k`, and `h_k` without constant term. If the SH constant terms
and slopes `B_k = (y_k U_k + l_k ρ_k)(0 - h_k) + y_k l_k σ_k`, `A_k = y_k U_k + l_k ρ_k` satisfy
the cross identity and `α_i(0) = b_i U_i(0) + l_i ρ_i(0) = 0`, then
`b_i l_i σ_i(0) α_j(0) = 0` (the `λ³` coefficient). -/
theorem sh_leading_cross {yi yj li lj Ui Uj ρi ρj σi σj hi hj : PowerSeries K}
    {bi bj ci cj : K}
    (hyi : yi = PowerSeries.C bi * PowerSeries.X) (hyj : yj = PowerSeries.C bj * PowerSeries.X)
    (hli : li = PowerSeries.C ci * PowerSeries.X) (hlj : lj = PowerSeries.C cj * PowerSeries.X)
    (hhi : PowerSeries.constantCoeff hi = 0) (hhj : PowerSeries.constantCoeff hj = 0)
    (hx : ((yi * Ui + li * ρi) * (0 - hi) + yi * li * σi) * (yj * Uj + lj * ρj) =
      ((yj * Uj + lj * ρj) * (0 - hj) + yj * lj * σj) * (yi * Ui + li * ρi))
    (hαi : bi * PowerSeries.constantCoeff Ui + ci * PowerSeries.constantCoeff ρi = 0) :
    bi * ci * PowerSeries.constantCoeff σi *
      (bj * PowerSeries.constantCoeff Uj + cj * PowerSeries.constantCoeff ρj) = 0 := by
  obtain ⟨ηi, rfl⟩ := PowerSeries.X_dvd_iff.mpr hhi
  obtain ⟨ηj, rfl⟩ := PowerSeries.X_dvd_iff.mpr hhj
  subst hyi hyj hli hlj
  set αi := PowerSeries.C bi * Ui + PowerSeries.C ci * ρi
  set αj := PowerSeries.C bj * Uj + PowerSeries.C cj * ρj
  have h3 : PowerSeries.X ^ 3 * ((-(αi * ηi) + PowerSeries.C bi * PowerSeries.C ci * σi) * αj -
      (-(αj * ηj) + PowerSeries.C bj * PowerSeries.C cj * σj) * αi) = 0 := by
    linear_combination hx
  have h0 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 PowerSeries.X_ne_zero)
  have hc := congrArg PowerSeries.constantCoeff h0
  have hαi' : PowerSeries.constantCoeff αi = 0 := by
    simp only [αi, map_add, map_mul, PowerSeries.constantCoeff_C]; exact hαi
  have hαj' : PowerSeries.constantCoeff αj =
      bj * PowerSeries.constantCoeff Uj + cj * PowerSeries.constantCoeff ρj := by
    simp only [αj, map_add, map_mul, PowerSeries.constantCoeff_C]
  simp only [map_sub, map_mul, map_add, map_neg, PowerSeries.constantCoeff_C, map_zero, hαi',
    hαj'] at hc
  linear_combination hc

/-- The ray `a = λ δ` of initial data. -/
def ccRay (δ : InitialVertex 4 → K) (u : InitialVertex 4) : PowerSeries K :=
  PowerSeries.C (δ u) * PowerSeries.X

theorem constantCoeff_ccRay (δ : InitialVertex 4 → K) (u : InitialVertex 4) :
    PowerSeries.constantCoeff (ccRay δ u) = 0 := by
  simp [ccRay]

private theorem cc_lowZ_zero (m : Fin 5) : lowZ (0 : InitialData 4 K) m = 0 := by
  funext v; unfold lowZ; split_ifs <;> rfl

private theorem cc_ins_ne_e : ∀ (k m : Fin 5) (w : Vertex 4), w ≠ bot4V →
    (Fin.insertNth k true w : Vertex 5) ≠ Fin.insertNth m true bot4V := by
  decide

private theorem cc_e_inj : ∀ (k m : Fin 5),
    (Fin.insertNth k true bot4V : Vertex 5) = Fin.insertNth m true bot4V → k = m := by
  decide

theorem cc_weight_lt {w : Vertex 4} (hw : Cube.weight w ≤ 2) (k : Fin 5) :
    Cube.weight (Fin.insertNth k true w : Vertex 5) < 4 := by
  rw [c123_weight_insertNth_true]; omega

/-- The initial vertex `ins(k, 1, w)` for a slot `w` of weight at most two. -/
def ccPin {w : Vertex 4} (hw : Cube.weight w ≤ 2) (k : Fin 5) : InitialVertex 4 :=
  ⟨Fin.insertNth k true w, cc_weight_lt hw k⟩

private theorem cc_pderiv_X_ne {v w : Vertex 4} (hvw : v ≠ w) :
    pderiv v (X w : MvPolynomial (Vertex 4) K) = 0 :=
  cc_pderiv_eq_zero (s := {w}) (X_mem_supported.mpr rfl) (by simpa using hvw)

variable {R U ρ σ h : MvPolynomial (Vertex 4) K} {p s : Vertex 4}

/-- The slope in the top value of the SH shape. -/
theorem sh_pderiv_top (hU : U ∈ supported K ccMid) (hρ : ρ ∈ supported K ccMid)
    (hσ : σ ∈ supported K ccMid) (hh : h ∈ supported K ccMid) (hpt : p ≠ top4V)
    (hst : s ≠ top4V)
    (hR : R = (X bot4V * U + (X p - X s) * ρ) * (X top4V - h) + X bot4V * (X p - X s) * σ) :
    pderiv top4V R = X bot4V * U + (X p - X s) * ρ := by
  have ht : top4V ∉ ccMid := fun h ↦ h.2 rfl
  rw [hR]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X_self,
    cc_pderiv_X_ne hpt.symm, cc_pderiv_X_ne hst.symm, cc_pderiv_X_ne bot4V_ne_top4V'.symm,
    cc_pderiv_eq_zero hU ht, cc_pderiv_eq_zero hρ ht, cc_pderiv_eq_zero hσ ht,
    cc_pderiv_eq_zero hh ht]
  ring

/-- `c11 = U` for the SH shape. -/
theorem sh_botTopC11 (hU : U ∈ supported K ccMid) (hρ : ρ ∈ supported K ccMid)
    (hσ : σ ∈ supported K ccMid) (hh : h ∈ supported K ccMid) (hpt : p ≠ top4V)
    (hst : s ≠ top4V) (hpb : p ≠ bot4V) (hsb : s ≠ bot4V)
    (hR : R = (X bot4V * U + (X p - X s) * ρ) * (X top4V - h) + X bot4V * (X p - X s) * σ) :
    botTopC11 R = U := by
  have hb : bot4V ∉ ccMid := fun h ↦ h.1 rfl
  rw [botTopC11, sh_pderiv_top hU hρ hσ hh hpt hst hR]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X_self,
    cc_pderiv_X_ne hpb.symm, cc_pderiv_X_ne hsb.symm, cc_pderiv_eq_zero hU hb, cc_pderiv_eq_zero hρ hb]
  ring

/-- **Corollary SH (LO-CC4).** Over an infinite field, let `p ≠ s` be slots of weight one or two,
`l = X_p - X_s`, and `U, ρ, σ, h` polynomials in the fourteen middle variables with
`U(0), ρ(0), σ(0) ≠ 0` and `h(0) = 0`. Then the multiaffine polynomial
`R = (X_b U + l ρ)(X_t - h) + X_b l σ` is not `Consistent5`. -/
theorem not_consistent5_sh [Infinite K] (hps : p ≠ s) (hpb : p ≠ bot4V) (hsb : s ≠ bot4V)
    (hp2 : Cube.weight p ≤ 2) (hs2 : Cube.weight s ≤ 2)
    (hU : U ∈ supported K ccMid) (hρ : ρ ∈ supported K ccMid)
    (hσ : σ ∈ supported K ccMid) (hh : h ∈ supported K ccMid)
    (hU0 : MvPolynomial.constantCoeff U ≠ 0) (hρ0 : MvPolynomial.constantCoeff ρ ≠ 0)
    (hσ0 : MvPolynomial.constantCoeff σ ≠ 0) (hh0 : MvPolynomial.constantCoeff h = 0)
    (hR : R = (X bot4V * U + (X p - X s) * ρ) * (X top4V - h) + X bot4V * (X p - X s) * σ)
    (hMA : IsMultiAffine R) : ¬ Consistent5 (polyFn R) := by
  classical
  intro hc
  have hpt : p ≠ top4V := by rintro rfl; exact absurd hp2 (by decide)
  have hst : s ≠ top4V := by rintro rfl; exact absurd hs2 (by decide)
  set u0 := MvPolynomial.constantCoeff U
  set r0 := MvPolynomial.constantCoeff ρ
  set s0 := MvPolynomial.constantCoeff σ
  -- the evaluation of `R` with all middle values zero
  have hRbt (t : K) : eval (update (0 : Vertex 4 → K) bot4V t) R = 0 := by
    have hz : ∀ P ∈ supported K ccMid,
        eval (update (0 : Vertex 4 → K) bot4V t) P = MvPolynomial.constantCoeff P := by
      intro P hP
      rw [eval_eq_of_mem_supported hP (y := 0) fun v hv ↦ update_of_ne hv.1 _ _,
        MvPolynomial.eval_zero]
    rw [hR]
    simp only [map_add, map_mul, map_sub, eval_X, hz h hh, hh0, update_of_ne hpb,
      update_of_ne hsb, update_of_ne bot4V_ne_top4V'.symm]
    simp
  -- the lower faces at infinity at `a = 0`
  have hA0 (m : Fin 5) : eval 0 (lowerAInf4 (polyFn R) m) = u0 := by
    rw [eval_lowerAInf4_polyFn hMA, cc_lowZ_zero,
      sh_botTopC11 hU hρ hσ hh hpt hst hpb hsb hR, MvPolynomial.eval_zero]
  have hB0 (m : Fin 5) : eval 0 (lowerBInf4 (polyFn R) m) = 0 := by
    rw [eval_lowerBInf4_polyFn hMA, eval_botTopC10_eq_sub hMA, cc_lowZ_zero, hRbt, hRbt,
      sub_self]
  -- the data `δ`
  let E0 := ccE 0
  let E1 := ccE 1
  let P0 := ccPin hp2 0
  let S0 := ccPin hs2 0
  let P1 := ccPin hp2 1
  let S1 := ccPin hs2 1
  have hPE (k m : Fin 5) : ccPin hp2 k ≠ ccE m := fun h ↦
    cc_ins_ne_e k m p hpb (congrArg Subtype.val h)
  have hSE (k m : Fin 5) : ccPin hs2 k ≠ ccE m := fun h ↦
    cc_ins_ne_e k m s hsb (congrArg Subtype.val h)
  have hE01 : E0 ≠ E1 := fun h ↦ absurd (cc_e_inj 0 1 (congrArg Subtype.val h)) (by decide)
  have hSP0 : S0 ≠ P0 := fun h ↦
    hps (c123_insertNth_inj 0 true s p (congrArg Subtype.val h)).symm
  let δ0 : InitialVertex 4 → K := update 0 P0 1
  let δ1 : InitialVertex 4 → K := update δ0 E0 (-r0 / u0)
  let lj : K := δ1 P1 - δ1 S1
  let δ : InitialVertex 4 → K := update δ1 E1 ((1 - r0 * lj) / u0)
  have hP0E0 : P0 ≠ E0 := hPE 0 0
  have hP0E1 : P0 ≠ E1 := hPE 0 1
  have hS0E0 : S0 ≠ E0 := hSE 0 0
  have hS0E1 : S0 ≠ E1 := hSE 0 1
  have hP1E1 : P1 ≠ E1 := hPE 1 1
  have hS1E1 : S1 ≠ E1 := hSE 1 1
  have hδE0 : δ E0 = -r0 / u0 := by
    simp only [δ, δ1, update_of_ne hE01, update_self]
  have hδE1 : δ E1 = (1 - r0 * lj) / u0 := by simp only [δ, update_self]
  have hδP0 : δ P0 = 1 := by
    simp only [δ, δ1, δ0, update_of_ne hP0E1, update_of_ne hP0E0, update_self]
  have hδS0 : δ S0 = 0 := by
    simp only [δ, δ1, δ0, update_of_ne hS0E1, update_of_ne hS0E0, update_of_ne hSP0,
      Pi.zero_apply]
  have hδP1 : δ P1 = δ1 P1 := by simp only [δ, update_of_ne hP1E1]
  have hδS1 : δ S1 = δ1 S1 := by simp only [δ, update_of_ne hS1E1]
  -- the path and its profiles
  set a := ccRay δ
  have hcc (P : 𝓡) :
      PowerSeries.constantCoeff (eval₂ PowerSeries.C a P) = eval 0 P := by
    rw [constantCoeff_eval₂_of_constantCoeff_eq_zero a (constantCoeff_ccRay δ),
      MvPolynomial.eval_zero]
  have hq (m : Fin 5) :
      PowerSeries.constantCoeff (eval₂ PowerSeries.C a (lowerAInf4 (polyFn R) m)) ≠ 0 := by
    rw [hcc, hA0]; exact hU0
  set y := infUpSer (polyFn R) a
  have hy0 (k : Fin 5) (v : Vertex 4) : PowerSeries.constantCoeff (y k v) = 0 := by
    simp only [y, infUpSer]
    split_ifs
    · exact constantCoeff_ccRay δ _
    · rw [map_mul, map_neg, hcc, hB0, neg_zero, zero_mul]
    · exact map_zero _
  have hyw (k : Fin 5) {w : Vertex 4} (hw : Cube.weight (Fin.insertNth k true w : Vertex 5) < 4) :
      y k w = PowerSeries.C (δ ⟨_, hw⟩) * PowerSeries.X := by
    simp only [y, infUpSer, hw, ↓reduceDIte]; rfl
  have hyt (k : Fin 5) : y k top4V = 0 := by
    simp [y, infUpSer, cc_weight_top k]
  have hyB (k : Fin 5) : y k bot4V = PowerSeries.C (δ (ccE k)) * PowerSeries.X :=
    hyw k (ccE k).2
  have hyl (k : Fin 5) : y k p - y k s =
      PowerSeries.C (δ (ccPin hp2 k) - δ (ccPin hs2 k)) * PowerSeries.X := by
    rw [hyw k (cc_weight_lt hp2 k), hyw k (cc_weight_lt hs2 k), map_sub]
    simp only [ccPin]
    ring
  have hB (k : Fin 5) : eval₂ PowerSeries.C (y k) (killVarBT top4V R) =
      (y k bot4V * eval₂ PowerSeries.C (y k) U + (y k p - y k s) * eval₂ PowerSeries.C (y k) ρ) *
          (0 - eval₂ PowerSeries.C (y k) h) +
        y k bot4V * (y k p - y k s) * eval₂ PowerSeries.C (y k) σ := by
    rw [eval₂_killVarBT, show update (y k) top4V 0 = y k by rw [update_eq_self_iff, hyt], hR]
    simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, hyt]
  have hA (k : Fin 5) : eval₂ PowerSeries.C (y k) (pderiv top4V R) =
      y k bot4V * eval₂ PowerSeries.C (y k) U + (y k p - y k s) * eval₂ PowerSeries.C (y k) ρ := by
    rw [sh_pderiv_top hU hρ hσ hh hpt hst hR]
    simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_X]
  have hx := infSeries_cross hMA hc a hq 0 1
  rw [hB, hB, hA, hA] at hx
  have hccy (k : Fin 5) (P : MvPolynomial (Vertex 4) K) :
      PowerSeries.constantCoeff (eval₂ PowerSeries.C (y k) P) = MvPolynomial.constantCoeff P :=
    constantCoeff_eval₂_of_constantCoeff_eq_zero (y k) (hy0 k) P
  have hu0 : u0 ≠ 0 := hU0
  have key := sh_leading_cross (hyB 0) (hyB 1) (hyl 0) (hyl 1)
    (by rw [hccy, hh0]) (by rw [hccy, hh0]) hx (by
      rw [hccy, hccy]
      change δ E0 * u0 + (δ P0 - δ S0) * r0 = 0
      rw [hδE0, hδP0, hδS0]
      field_simp
      ring)
  rw [hccy, hccy, hccy] at key
  change δ E0 * (δ P0 - δ S0) * s0 * (δ E1 * u0 + (δ P1 - δ S1) * r0) = 0 at key
  rw [hδE0, hδP0, hδS0, hδE1, hδP1, hδS1] at key
  have hfin : δ1 P1 - δ1 S1 = lj := rfl
  rw [hfin] at key
  have : -r0 / u0 * (1 - 0) * s0 * ((1 - r0 * lj) / u0 * u0 + lj * r0) = -r0 / u0 * s0 := by
    field_simp
    ring
  rw [this] at key
  exact (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hρ0) hu0) hσ0) key

end SH

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
