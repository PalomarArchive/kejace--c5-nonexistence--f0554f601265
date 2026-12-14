/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2PairAlgebra
public import IntegrableSystems.BHCC.Consistent5Cross

/-!
# The bottom at infinity (LO-R3-3) and Theorem C∞ (LO-R3-4)

This file formalizes Lemma INF and Theorem C∞ of the round
`docs/research/rounds/20261205-O1-r3-bottom-infinity/` (objectives LO-R3-3 and LO-R3-4 of
`scripts/cas/o1-r3-dpv/results/LEAN-OBJECTIVES.md`), with the rational-function hypothesis
(P2'_S) of Theorem C∞ kept as the explicit open Prop `InfCommonField`, in the polynomial style of
`FourFaceRatio`, and the dominance of the faces kept as the explicit Prop `InfFaceDominant`, in
the style of `FaceOneDom`.

## Lemma INF: the coefficient of `X_∅ ^ 8` in `crossPoly4`

In the ring `𝓡` of the 26 initial values of the 5-cube, the bottom value `X_∅` occurs only in the
lower faces, as their bottom vertex. Each lower pair `(-lowerB4 m, lowerA4 m)` is affine in `X_∅`,
and `homog4` is multilinear in the pairs, so `upperB4 i` and `upperA4 i` have degree at most `4`
in `X_∅` and their `X_∅ ^ 4` coefficients are `homog4` with the *pairs at infinity*
`(-lowerBInf4 m, lowerAInf4 m)` at the four weight-three slots of upper face `i`. Here
`lowerBInf4 m` and `lowerAInf4 m` are the `X_∅`-coefficients of `lowerB4 m` and `lowerA4 m`
(`homog4` with bottom pair `(1, 0)`); for `Q = polyFn R` they are `c10` and `c11` of `R` on the
middle values of lower face `m`, so `-lowerBInf4 m / lowerAInf4 m` is the lower top `tt` at
infinity.

The coefficient is extracted pointwise, with the algebra map `evT a : 𝓡 → K[T]` sending `X_∅ ↦ T`
and every other variable `X_M` to the constant `a M`, and with `homog4_natDegree_coeff`: for pairs of `T`-degree at most
`e v`, `homog4` has degree at most `∑ e v` and its top coefficient is `homog4` of the top
coefficients.

## Theorem C∞

`psiInf Q a i` is the profile `Ψ_i(a)` of upper face `i` with the lower tops at infinity:
the initial values at the slots of weight at most two, `ttInf4 Q m a` at the weight-three slot
whose 5-cube vertex misses `m`, and `0` at the top. On the good set `InfGood Q a` (every
`lowerAInf4 m` nonzero at `a`), Lemma INF gives `B(Ψ_i) A(Ψ_j) = B(Ψ_j) A(Ψ_i)` with
`B = killVarBT top R`, `A = ∂_top R`. If the faces in `S` are dominant and every ratio `N / D`
common to the faces in `S` lies in `K(X_Σ)` for a set `Σ` of non-top slots missing some non-top
slot `σ` (P2'_S), then `B / A ∈ K(X_Σ)`, i.e. `B Q' = A P` with `P, Q'` in the variables of `Σ`,
`Q' ≠ 0`; then `R Q' = A (P + X_top Q')`, which irreducibility and full support exclude.

## Main results

* `homog4_natDegree_coeff`, `evT_homog4`: the coefficient engine.
* `lowerBInf4`, `lowerAInf4`, `upperBInf4`, `upperAInf4`: the polynomials at infinity.
* `eval_upperInf_cross_of_crossPoly4_eq_zero`: `crossPoly4 Q i j = 0` gives
  `B∞_i(a) A∞_j(a) = B∞_j(a) A∞_i(a)` at every `a` (no hypothesis on `Q`);
  `upperInf_cross_of_crossPoly4_eq_zero`: the polynomial identity over an infinite field.
* `upperInf_cross_of_consistent5` (**LO-R3-3**): the same from `MultiAffine4 Q` and `Consistent5 Q`
  over an infinite field.
* `psiInf_cross_poly`: the pointwise form `B(Ψ_i) A(Ψ_j) = B(Ψ_j) A(Ψ_i)` for `Q = polyFn R`.
* `InfFaceDominant` (open, dominance of `Ψ_i`), `InfCommonField` (open, P2'_S).
* `false_of_infCommonField` (**LO-R3-4**, Theorem C∞): an `AllDegCandidate` with dominant faces `S`
  satisfying P2'_S for a proper `Σ` does not exist.
* `false_of_dpv_infCommonField`: a `DoublePoleVanishData` polynomial `Q` does not exist if, for
  `R = complementPoly Q`, some set `S` of faces is dominant and satisfies P2'_S for a proper `Σ`.

The open inputs are `InfFaceDominant` and `InfCommonField`. The round certifies P2'_S only per
2-jet at a layered point (Lie criterion and `lie_inf.py`); the step from that certificate to the
global `InfCommonField` (the Lie criterion itself and its APPLICATION to actual DPV jets) is not
formalized. The value of `r = globalMinOrderBT` plays no role in the implication proved here.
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

/-! ### The coefficient engine -/

/-- Non-uniform top coefficient of a product: if `deg f_i ≤ e_i`, the product has degree at most
`∑ e_i` and its coefficient there is the product of the coefficients `[T^{e_i}] f_i`. -/
theorem natDegree_coeff_prod_le {A ι : Type*} [CommRing A] [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial A) (e : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ e i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (f i).coeff (e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add ha' h1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ha' h1, h2]⟩

private theorem homog4_term_split {A : Type*} [CommRing A] (S : Finset (Vertex 4))
    (n d : Vertex 4 → A) :
    (∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v) = ∏ v, (if v ∈ S then n v else d v - n v) := by
  classical
  rw [← Finset.prod_mul_prod_compl S (fun v ↦ if v ∈ S then n v else d v - n v)]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦ by simp [hv]
  · exact Finset.prod_congr rfl fun v hv ↦ by simp [Finset.mem_compl.mp hv]

/-- A weighted sum `∑ S, q S • f S` over a finite type (the shape of `homog4`). Kept as a
definition so that coefficient arguments run over an abstract index type: over the concrete index
`Finset (Vertex 4)` the kernel otherwise unfolds the `2 ^ 16`-term sum. -/
def homSum {ι B : Type*} [Fintype ι] [CommRing B] [Algebra K B] (q : ι → K) (f : ι → B) : B :=
  ∑ S, algebraMap K B (q S) * f S

/-- `homog4` as a `homSum` of products over all sixteen slots. -/
theorem homog4_eq_homSum {A : Type*} [CommRing A] [Algebra K A] (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → A) :
    homog4 Q n d = homSum (fun S : Finset (Vertex 4) ↦ Q (boolVec4 S))
      (fun S ↦ ∏ v, (if v ∈ S then n v else d v - n v)) := by
  unfold homog4 homSum
  exact Finset.sum_congr rfl fun S _ ↦ by rw [homog4_term_split]

/-- Degree and top coefficient of a `homSum` of polynomials of degree at most `N`. -/
theorem homSum_natDegree_coeff {ι : Type*} [Fintype ι]
    (q : ι → K) (f : ι → Polynomial K) (N : ℕ) (g : ι → K)
    (h : ∀ S, (f S).natDegree ≤ N ∧ (f S).coeff N = g S) :
    (homSum q f).natDegree ≤ N ∧ (homSum q f).coeff N = homSum q g := by
  unfold homSum
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
    rw [Polynomial.algebraMap_apply]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (h S).1
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, (h S).2]

/-- **Top coefficient of a homogenization over `K[T]`.** If every pair `(n v, d v)` has `T`-degree
at most `e v`, with coefficients `nc v`, `dc v` at `T ^ e v`, then `homog4 Q n d` has degree at most
`∑ e v`, with top coefficient `homog4 Q nc dc`. -/
theorem homog4_natDegree_coeff (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) (e : Vertex 4 → ℕ) (nc dc : Vertex 4 → K)
    (hn : ∀ v, (n v).natDegree ≤ e v ∧ (n v).coeff (e v) = nc v)
    (hd : ∀ v, (d v).natDegree ≤ e v ∧ (d v).coeff (e v) = dc v) :
    (homog4 Q n d).natDegree ≤ ∑ v, e v ∧ (homog4 Q n d).coeff (∑ v, e v) = homog4 Q nc dc := by
  have hterm : ∀ S : Finset (Vertex 4),
      (∏ v, (if v ∈ S then n v else d v - n v)).natDegree ≤ ∑ v, e v ∧
        (∏ v, (if v ∈ S then n v else d v - n v)).coeff (∑ v, e v) =
          ∏ v, (if v ∈ S then nc v else dc v - nc v) := by
    intro S
    have h := natDegree_coeff_prod_le Finset.univ (fun v ↦ if v ∈ S then n v else d v - n v) e
      fun v _ ↦ by
        split_ifs
        · exact (hn v).1
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hd v).1 (hn v).1)
    refine ⟨h.1, h.2.trans (Finset.prod_congr rfl fun v _ ↦ ?_)⟩
    split_ifs
    · exact (hn v).2
    · rw [Polynomial.coeff_sub, (hn v).2, (hd v).2]
  rw [homog4_eq_homSum, homog4_eq_homSum]
  exact homSum_natDegree_coeff _ _ _ _ hterm

/-! ### The substitution `X_∅ ↦ T` -/

/-- The bottom vertex `∅` of the 5-cube, as an initial vertex. -/
def botI : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

local notation "𝓡" => MvPolynomial (InitialVertex 4) K

section InfSub

/-- The substitution `X_∅ ↦ T` at the data `a`: every other initial value `X_M` goes to the
constant `a M` of `K[T]`. (Working over `K[T]` rather than `𝓡[T]` keeps the instance paths of the
coefficient lemmas small.) -/
def evT (a : InitialData 4 K) : 𝓡 →ₐ[K] Polynomial K :=
  aeval fun M ↦ if M = botI then Polynomial.X else Polynomial.C (a M)

theorem evT_X_botI (a : InitialData 4 K) : evT a (X botI : 𝓡) = Polynomial.X := by
  simp [evT]

theorem evT_X_of_ne (a : InitialData 4 K) {M : InitialVertex 4} (hM : M ≠ botI) :
    evT a (X M : 𝓡) = Polynomial.C (a M) := by
  simp [evT, hM]

theorem evT_zero (a : InitialData 4 K) : evT a (0 : 𝓡) = Polynomial.C (eval a 0) := by simp

theorem evT_one (a : InitialData 4 K) : evT a (1 : 𝓡) = Polynomial.C (eval a 1) := by simp

/-- `evT a` commutes with `homog4`. Stated at the concrete ring (not for a general algebra map), so
that its instance paths are those of the statements below: unifying the two paths of `Semiring 𝓡`
under `homog4` exhausts the recursion limit. -/
theorem evT_homog4 (a : InitialData 4 K) (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → 𝓡) :
    evT a (homog4 Q n d) = homog4 Q (fun v ↦ evT a (n v)) (fun v ↦ evT a (d v)) := by
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes]

theorem insertNth_false_eq_bot_iff (m : Fin 5) (v : Vertex 4) :
    (Fin.insertNth m false v : Vertex 5) = (fun _ ↦ false) ↔ v = bot4V := by
  revert m v; decide

theorem insertNth_true_ne_bot (i : Fin 5) (v : Vertex 4) :
    (Fin.insertNth i true v : Vertex 5) ≠ (fun _ ↦ false) := by
  revert i v; decide

theorem weight_insertNth_true_top4 (i : Fin 5) :
    Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
  revert i; decide

theorem weight_insertNth_true_le (i : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) ≤ 4 := by
  revert i v; decide

/-! ### Lower faces at infinity -/

variable (Q : (Vertex 4 → K) → K)

/-- The `X_∅`-coefficient of `lowerB4 m` (bottom pair `(1, 0)`); `c10` of lower face `m`. -/
def lowerBInf4 (m : Fin 5) : 𝓡 :=
  homog4 Q (update (lowerVec4 0 m) bot4V 1) (update 1 bot4V 0)

/-- The `X_∅`-coefficient of `lowerA4 m`; `c11` of lower face `m`. -/
def lowerAInf4 (m : Fin 5) : 𝓡 :=
  homog4 Q (update (lowerVec4 1 m) bot4V 1) (update 1 bot4V 0) - lowerBInf4 Q m

/-- The `T`-degree of the slot `v` of a lower face: `1` at the bottom, `0` elsewhere. -/
def eBot (v : Vertex 4) : ℕ := if v = bot4V then 1 else 0

theorem sum_eBot : ∑ v, eBot v = 1 := by
  simp [eBot]

variable {Q}

private theorem evT_lowerVec4 (a : InitialData 4 K) {c : 𝓡} (hc : evT a c = Polynomial.C (eval a c))
    (m : Fin 5) (v : Vertex 4) :
    (evT a (lowerVec4 c m v)).natDegree ≤ eBot v ∧
      (evT a (lowerVec4 c m v)).coeff (eBot v) = eval a (update (lowerVec4 c m) bot4V 1 v) := by
  by_cases hv : v = bot4V
  · subst hv
    have hb : Cube.weight (Fin.insertNth m false bot4V : Vertex 5) < 4 :=
      lt_of_eq_of_lt (by revert m; decide) (by decide : 0 < 4)
    have hM : (⟨_, hb⟩ : InitialVertex 4) = botI :=
      Subtype.ext ((insertNth_false_eq_bot_iff m bot4V).2 rfl)
    have hl : lowerVec4 c m bot4V = X botI := by
      simp only [lowerVec4, hb, ↓reduceDIte, hM]
    simp only [hl, evT_X_botI, eBot, ↓reduceIte, update_self, map_one]
    exact ⟨Polynomial.natDegree_X_le, Polynomial.coeff_X_one⟩
  · have he : eBot v = 0 := by simp [eBot, hv]
    rw [he, update_of_ne hv]
    unfold lowerVec4
    split_ifs with h
    · have hM : (⟨_, h⟩ : InitialVertex 4) ≠ botI := fun h' ↦
        hv ((insertNth_false_eq_bot_iff m v).1 (congrArg Subtype.val h'))
      rw [evT_X_of_ne a hM]
      simp
    · rw [hc]; simp

private theorem evT_one_slot (a : InitialData 4 K) (v : Vertex 4) :
    (evT a ((1 : Vertex 4 → 𝓡) v)).natDegree ≤ eBot v ∧
      (evT a ((1 : Vertex 4 → 𝓡) v)).coeff (eBot v) =
        eval a (update (1 : Vertex 4 → 𝓡) bot4V 0 v) := by
  by_cases hv : v = bot4V
  · subst hv; simp [eBot, Polynomial.coeff_one]
  · simp [eBot, hv]

theorem evT_homog4_lowerVec4 (a : InitialData 4 K) {c : 𝓡}
    (hc : evT a c = Polynomial.C (eval a c)) (m : Fin 5) :
    (evT a (homog4 Q (lowerVec4 c m) 1)).natDegree ≤ 1 ∧
      (evT a (homog4 Q (lowerVec4 c m) 1)).coeff 1 =
        eval a (homog4 Q (update (lowerVec4 c m) bot4V 1) (update 1 bot4V 0)) := by
  rw [evT_homog4, eval_homog4, ← sum_eBot]
  exact homog4_natDegree_coeff Q
    (fun v ↦ evT a (lowerVec4 c m v)) (fun v ↦ evT a ((1 : Vertex 4 → 𝓡) v)) eBot
    (fun v ↦ eval a (update (lowerVec4 c m) bot4V 1 v))
    (fun v ↦ eval a (update (1 : Vertex 4 → 𝓡) bot4V 0 v))
    (fun v ↦ evT_lowerVec4 a hc m v) (fun v ↦ evT_one_slot a v)

theorem evT_lowerB4 (a : InitialData 4 K) (m : Fin 5) :
    (evT a (lowerB4 Q m)).natDegree ≤ 1 ∧
      (evT a (lowerB4 Q m)).coeff 1 = eval a (lowerBInf4 Q m) :=
  evT_homog4_lowerVec4 a (evT_zero a) m

theorem evT_lowerA4 (a : InitialData 4 K) (m : Fin 5) :
    (evT a (lowerA4 Q m)).natDegree ≤ 1 ∧
      (evT a (lowerA4 Q m)).coeff 1 = eval a (lowerAInf4 Q m) := by
  have h1 := evT_homog4_lowerVec4 (Q := Q) a (evT_one a) m
  have h0 := evT_lowerB4 (Q := Q) a m
  rw [lowerA4, map_sub]
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le h1.1 h0.1), ?_⟩
  rw [Polynomial.coeff_sub, h1.2, h0.2, lowerAInf4, map_sub]

/-! ### Upper faces at infinity -/

variable (Q)

/-- Numerators of the upper pairs at infinity of face `i`: the initial value at the slots of
weight at most two (5-cube weight below four), `-lowerBInf4 m` at the slot whose 5-cube vertex
misses `m`, and `c` at the top. -/
def upperNInf4 (c : 𝓡) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then X ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    -lowerBInf4 Q (missCoord (Fin.insertNth i true v))
  else c

/-- Denominators of the upper pairs at infinity of face `i`. -/
def upperDInf4 (c : 𝓡) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if Cube.weight (Fin.insertNth i true v) < 4 then 1
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    lowerAInf4 Q (missCoord (Fin.insertNth i true v))
  else c

/-- The `X_∅ ^ 4` coefficient of `upperB4 i`: constant term at infinity of upper face `i`. -/
def upperBInf4 (i : Fin 5) : 𝓡 := homog4 Q (upperNInf4 Q 0 i) (upperDInf4 Q 1 i)

/-- The `X_∅ ^ 4` coefficient of `upperA4 i`: slope at infinity of upper face `i`. -/
def upperAInf4 (i : Fin 5) : 𝓡 := homog4 Q (upperNInf4 Q 1 i) (upperDInf4 Q 0 i)

/-- The `T`-degree of the slot `v` of upper face `i`: `1` at the weight-three slots. -/
def eUp (i : Fin 5) (v : Vertex 4) : ℕ :=
  if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then 1 else 0

variable {Q}

private theorem evT_upperN4 (a : InitialData 4 K) {c : 𝓡}
    (hc : evT a c = Polynomial.C (eval a c)) (i : Fin 5) (v : Vertex 4) :
    (evT a (upperN4 Q c i v)).natDegree ≤ eUp i v ∧
      (evT a (upperN4 Q c i v)).coeff (eUp i v) = eval a (upperNInf4 Q c i v) := by
  unfold upperN4 upperNInf4 eUp
  split_ifs with h1 h2
  · omega
  · have hM : (⟨_, h1⟩ : InitialVertex 4) ≠ botI := fun h' ↦
      insertNth_true_ne_bot i v (congrArg Subtype.val h')
    rw [evT_X_of_ne a hM]; simp
  · have h := evT_lowerB4 (Q := Q) a (missCoord (Fin.insertNth i true v))
    rw [map_neg, Polynomial.natDegree_neg, Polynomial.coeff_neg, h.2, map_neg]
    exact ⟨h.1, rfl⟩
  · rw [hc]; simp

private theorem evT_upperD4 (a : InitialData 4 K) {c : 𝓡}
    (hc : evT a c = Polynomial.C (eval a c)) (i : Fin 5) (v : Vertex 4) :
    (evT a (upperD4 Q c i v)).natDegree ≤ eUp i v ∧
      (evT a (upperD4 Q c i v)).coeff (eUp i v) = eval a (upperDInf4 Q c i v) := by
  unfold upperD4 upperDInf4 eUp
  split_ifs with h1 h2
  · omega
  · simp
  · exact evT_lowerA4 (Q := Q) a (missCoord (Fin.insertNth i true v))
  · rw [hc]; simp

theorem evT_upper (a : InitialData 4 K) {c c' : 𝓡}
    (hc : evT a c = Polynomial.C (eval a c)) (hc' : evT a c' = Polynomial.C (eval a c'))
    (i : Fin 5) :
    (evT a (homog4 Q (upperN4 Q c i) (upperD4 Q c' i))).natDegree ≤ ∑ v, eUp i v ∧
      (evT a (homog4 Q (upperN4 Q c i) (upperD4 Q c' i))).coeff (∑ v, eUp i v) =
        eval a (homog4 Q (upperNInf4 Q c i) (upperDInf4 Q c' i)) := by
  rw [evT_homog4, eval_homog4]
  exact homog4_natDegree_coeff Q
    (fun v ↦ evT a (upperN4 Q c i v)) (fun v ↦ evT a (upperD4 Q c' i v)) (eUp i)
    (fun v ↦ eval a (upperNInf4 Q c i v)) (fun v ↦ eval a (upperDInf4 Q c' i v))
    (fun v ↦ evT_upperN4 (Q := Q) a hc i v) (fun v ↦ evT_upperD4 (Q := Q) a hc' i v)

theorem evT_upperB4 (a : InitialData 4 K) (i : Fin 5) :
    (evT a (upperB4 Q i)).natDegree ≤ ∑ v, eUp i v ∧
      (evT a (upperB4 Q i)).coeff (∑ v, eUp i v) = eval a (upperBInf4 Q i) :=
  evT_upper a (evT_zero a) (evT_one a) i

theorem evT_upperA4 (a : InitialData 4 K) (i : Fin 5) :
    (evT a (upperA4 Q i)).natDegree ≤ ∑ v, eUp i v ∧
      (evT a (upperA4 Q i)).coeff (∑ v, eUp i v) = eval a (upperAInf4 Q i) :=
  evT_upper a (evT_one a) (evT_zero a) i

/-! ### Lemma INF -/

/-- **Lemma INF, pointwise.** If the cleared cross `C₄(i, j)` vanishes, so does its
`X_∅`-leading coefficient at every value `a` of the other 25 initial values:
`B∞_i(a) A∞_j(a) = B∞_j(a) A∞_i(a)`. No hypothesis on `Q`. -/
theorem eval_upperInf_cross_of_crossPoly4_eq_zero {i j : Fin 5} (h : crossPoly4 Q i j = 0)
    (a : InitialData 4 K) :
    eval a (upperBInf4 Q i) * eval a (upperAInf4 Q j) =
      eval a (upperBInf4 Q j) * eval a (upperAInf4 Q i) := by
  have hBi := evT_upperB4 (Q := Q) a i
  have hBj := evT_upperB4 (Q := Q) a j
  have hAi := evT_upperA4 (Q := Q) a i
  have hAj := evT_upperA4 (Q := Q) a j
  have h' := congrArg (fun p ↦ (evT a p).coeff (∑ v, eUp i v + ∑ v, eUp j v)) h
  simp only [crossPoly4, map_sub, map_mul, map_zero, Polynomial.coeff_sub,
    Polynomial.coeff_zero] at h'
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hBi.1 hAj.1, add_comm,
    Polynomial.coeff_mul_add_eq_of_natDegree_le hBj.1 hAi.1, hBi.2, hBj.2, hAi.2, hAj.2] at h'
  exact sub_eq_zero.mp h'

/-- **Lemma INF, polynomial form**, over an infinite field. -/
theorem upperInf_cross_of_crossPoly4_eq_zero [Infinite K] {i j : Fin 5}
    (h : crossPoly4 Q i j = 0) :
    upperBInf4 Q i * upperAInf4 Q j = upperBInf4 Q j * upperAInf4 Q i := by
  refine MvPolynomial.funext fun a ↦ ?_
  simp only [map_mul]
  exact eval_upperInf_cross_of_crossPoly4_eq_zero h a

/-- **LO-R3-3 (bottom at infinity).** Over an infinite field, for multiaffine `Q` with
`Consistent5 Q`, the upper faces at infinity satisfy `B∞_i A∞_j = B∞_j A∞_i` for all `i, j`. -/
theorem upperInf_cross_of_consistent5 [Infinite K] (hQ : MultiAffine4 Q) (hc : Consistent5 Q)
    (i j : Fin 5) : upperBInf4 Q i * upperAInf4 Q j = upperBInf4 Q j * upperAInf4 Q i :=
  upperInf_cross_of_crossPoly4_eq_zero (crossPoly4_eq_zero_of_consistent5 hQ hc i j)

end InfSub

/-! ### The profiles `Ψ_i` with the lower tops at infinity -/

variable (Q)

/-- The lower top at infinity `tt_m(a) = -c10(z_m) / c11(z_m)` of lower face `m`. -/
def ttInf4 (m : Fin 5) (a : InitialData 4 K) : K :=
  -eval a (lowerBInf4 Q m) / eval a (lowerAInf4 Q m)

/-- The good initial data: every `c11(z_m)` is nonzero. -/
def InfGood (a : InitialData 4 K) : Prop := ∀ m : Fin 5, eval a (lowerAInf4 Q m) ≠ 0

/-- The profile `Ψ_i(a)` of upper face `i` at infinity: initial values at the slots of 5-cube
weight below four, `tt_m(a)` at the slot whose 5-cube vertex misses `m`, and `0` at the top. -/
def psiInf (a : InitialData 4 K) (i : Fin 5) (v : Vertex 4) : K :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then a ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    ttInf4 Q (missCoord (Fin.insertNth i true v)) a
  else 0

/-- The scale `λ_i(a) = ∏_v eval_a (upperDInf4 1 i v)`. -/
def infScale (a : InitialData 4 K) (i : Fin 5) : K := ∏ v, eval a (upperDInf4 Q 1 i v)

variable {Q}

theorem infScale_ne_zero {a : InitialData 4 K} (ha : InfGood Q a) (i : Fin 5) :
    infScale Q a i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
  unfold upperDInf4
  split_ifs
  · simp
  · exact ha _
  · simp

private theorem homog4_eval_upperInf (hQ : MultiAffine4 Q) {a : InitialData 4 K}
    (ha : InfGood Q a) (i : Fin 5) (c : K) :
    homog4 Q (update (fun v ↦ eval a (upperNInf4 Q 0 i v)) top4V c)
        (fun v ↦ eval a (upperDInf4 Q 1 i v)) =
      infScale Q a i * Q (update (psiInf Q a i) top4V c) := by
  refine homog4_scaled hQ fun v ↦ ?_
  by_cases hv : v = top4V
  · subst hv
    have h5 := weight_insertNth_true_top4 i
    simp only [update_self, upperDInf4, h5]
    simp
  · have hle := weight_insertNth_true_le i v hv
    simp only [update_of_ne hv]
    unfold upperNInf4 upperDInf4 psiInf ttInf4
    split_ifs with h1 h2
    · simp
    · have := ha (missCoord (Fin.insertNth i true v))
      simp only [eval_neg]
      field_simp
    · omega

/-- Evaluation of `upperBInf4` on good data: `λ_i(a) · Q(Ψ_i(a))` (top value `0`). -/
theorem eval_upperBInf4 (hQ : MultiAffine4 Q) {a : InitialData 4 K} (ha : InfGood Q a)
    (i : Fin 5) :
    eval a (upperBInf4 Q i) = infScale Q a i * Q (update (psiInf Q a i) top4V 0) := by
  rw [← homog4_eval_upperInf hQ ha i 0, upperBInf4, eval_homog4]
  congr 1
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperNInf4, weight_insertNth_true_top4 i]
  · rw [update_of_ne hv]

/-- Evaluation of `upperAInf4` on good data: `λ_i(a)` times the slope of `Q` in the top value at
`Ψ_i(a)`. -/
theorem eval_upperAInf4 (hQ : MultiAffine4 Q) {a : InitialData 4 K} (ha : InfGood Q a)
    (i : Fin 5) :
    eval a (upperAInf4 Q i) = infScale Q a i *
      (Q (update (psiInf Q a i) top4V 1) - Q (update (psiInf Q a i) top4V 0)) := by
  have hn : (fun v ↦ eval a (upperNInf4 Q 1 i v)) =
      update (fun v ↦ eval a (upperNInf4 Q 0 i v)) top4V 1 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [upperNInf4, weight_insertNth_true_top4 i]
    · rw [update_of_ne hv]
      unfold upperNInf4
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd (weight_insertNth_true_le i v hv) (by omega)
  have hd1 : (fun v ↦ eval a (upperDInf4 Q 1 i v)) =
      update (fun v ↦ eval a (upperDInf4 Q 1 i v)) top4V 1 := by
    rw [eq_comm, update_eq_self_iff]
    simp [upperDInf4, weight_insertNth_true_top4 i]
  have hd0 : (fun v ↦ eval a (upperDInf4 Q 0 i v)) =
      update (fun v ↦ eval a (upperDInf4 Q 1 i v)) top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [upperDInf4, weight_insertNth_true_top4 i]
    · rw [update_of_ne hv]
      unfold upperDInf4
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd (weight_insertNth_true_le i v hv) (by omega)
  rw [upperAInf4, eval_homog4, hn, hd0, homog4_update_top, ← hd1,
    homog4_eval_upperInf hQ ha i 1, homog4_eval_upperInf hQ ha i 0]
  ring

/-- **Lemma INF, pointwise.** On good data, `B(Ψ_i) A(Ψ_j) = B(Ψ_j) A(Ψ_i)` with
`B(y) = Q(y, top = 0)` and `A(y)` the slope of `Q` in the top value. -/
theorem psiInf_cross [Infinite K] (hQ : MultiAffine4 Q) (hc : Consistent5 Q)
    {a : InitialData 4 K} (ha : InfGood Q a) (i j : Fin 5) :
    Q (update (psiInf Q a i) top4V 0) *
        (Q (update (psiInf Q a j) top4V 1) - Q (update (psiInf Q a j) top4V 0)) =
      Q (update (psiInf Q a j) top4V 0) *
        (Q (update (psiInf Q a i) top4V 1) - Q (update (psiInf Q a i) top4V 0)) := by
  have h := congrArg (MvPolynomial.eval a) (upperInf_cross_of_consistent5 hQ hc i j)
  simp only [map_mul, eval_upperBInf4 hQ ha, eval_upperAInf4 hQ ha] at h
  have hi := infScale_ne_zero ha i
  have hj := infScale_ne_zero ha j
  apply mul_left_cancel₀ (mul_ne_zero hi hj)
  linear_combination h

/-! ### Polynomial form for `Q = polyFn R` -/

theorem eval_update_top_of_mem_supported {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K nonTop4) (y : Vertex 4 → K) (c : K) :
    eval (update y top4V c) P = eval y P := by
  have h : (fun v ↦ if v = top4V then 0 else update y top4V c v) =
      fun v ↦ if v = top4V then 0 else y v := by
    funext v
    by_cases hv : v = top4V
    · simp [hv]
    · simp [hv]
  rw [← killTop_eq_self_of_mem_supported hP, eval_killTop, eval_killTop, h]

theorem eval_update_top_multiAffine {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (y : Vertex 4 → K) (c : K) :
    eval (update y top4V c) R =
      eval y (killVarBT top4V R) + c * eval y (pderiv top4V R) := by
  conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (hMA top4V)]
  rw [map_add, map_mul, eval_X, update_self,
    eval_update_top_of_mem_supported (killVarBT_top_mem_supported R),
    eval_update_top_of_mem_supported (pderiv_top_mem_supported (hMA top4V))]

/-- **Lemma INF for `R`.** On good data, `B(Ψ_i) A(Ψ_j) = B(Ψ_j) A(Ψ_i)` with
`B = killVarBT top R` and `A = ∂_top R`. -/
theorem psiInf_cross_poly [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hc : Consistent5 (polyFn R)) {a : InitialData 4 K} (ha : InfGood (polyFn R) a)
    (i j : Fin 5) :
    eval (psiInf (polyFn R) a i) (killVarBT top4V R) *
        eval (psiInf (polyFn R) a j) (pderiv top4V R) =
      eval (psiInf (polyFn R) a j) (killVarBT top4V R) *
        eval (psiInf (polyFn R) a i) (pderiv top4V R) := by
  have h := psiInf_cross (multiAffine4_polyFn hMA) hc ha i j
  simp only [polyFn, eval_update_top_multiAffine hMA] at h
  linear_combination h

/-! ### The open inputs and Theorem C∞ -/

/-- **Dominance of `Ψ_i`** (open): no nonzero polynomial in the `15` non-top slots vanishes at
`Ψ_i(a)` for every good `a`. Explicit hypothesis, in the style of `FaceOneDom`; not proved here. -/
def InfFaceDominant (Q : (Vertex 4 → K) → K) (i : Fin 5) : Prop :=
  ∀ P ∈ supported K nonTop4, (∀ a, InfGood Q a → eval (psiInf Q a i) P = 0) → P = 0

/-- **Open input P2'_S** (round `20261205-O1-r3-bottom-infinity`, Theorem C∞), stated
polynomially in the style of `FourFaceRatio`: for polynomials `N, D` in the `15` non-top slots
with `D(Ψ_i) ≢ 0` for `i ∈ S` and `N(Ψ_i) D(Ψ_j) = N(Ψ_j) D(Ψ_i)` on the good set for
`i, j ∈ S`, the ratio `N / D` lies in `K(X_σ : σ ∈ Σ)`: `N Q' = D P` with `P, Q'` in the variables
of `Σ` and `Q' ≠ 0`.

This is the informal (P2'_S) "every `Φ` with `Φ ∘ Ψ_i = Φ ∘ Ψ_j` for `i, j ∈ S` lies in `K(X_Σ)`"
with `Φ = N / D`. The round certifies it only per 2-jet at a layered point, through the Lie
criterion and the census `lie_inf.py`; it is only plausible for `2 ≤ S.card`. It is **not**
proved here. -/
def InfCommonField (Q : (Vertex 4 → K) → K) (S : Finset (Fin 5)) (Sg : Set (Vertex 4)) : Prop :=
  ∀ N D : MvPolynomial (Vertex 4) K, N ∈ supported K nonTop4 → D ∈ supported K nonTop4 →
    (∀ i ∈ S, ∃ a, InfGood Q a ∧ eval (psiInf Q a i) D ≠ 0) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ a, InfGood Q a →
      eval (psiInf Q a i) N * eval (psiInf Q a j) D =
        eval (psiInf Q a j) N * eval (psiInf Q a i) D) →
    ∃ P Q' : MvPolynomial (Vertex 4) K, P ∈ supported K Sg ∧ Q' ∈ supported K Sg ∧ Q' ≠ 0 ∧
      N * Q' = D * P

theorem degreeOf_eq_zero_of_mem_supported {s : Set (Vertex 4)} {P : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K s) {v : Vertex 4} (hv : v ∉ s) : P.degreeOf v = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact hv (hP (Finset.mem_coe.mpr (mem_vars_iff_degreeOf_ne_zero.mpr h)))

/-- **The irreducibility step of Theorem C∞.** For `R` multiaffine, irreducible, with full
support, `B / A` (`B = killVarBT top R`, `A = ∂_top R`) is not a ratio of polynomials in a set
`Σ` of non-top slots missing a non-top slot `σ`. -/
theorem false_of_ratio_supported {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hirr : Irreducible R) (hfull : FullSupport R) {Sg : Set (Vertex 4)} (hSg : top4V ∉ Sg)
    {σ : Vertex 4} (hσt : σ ≠ top4V) (hσ : σ ∉ Sg) {P Q' : MvPolynomial (Vertex 4) K}
    (hP : P ∈ supported K Sg) (hQ' : Q' ∈ supported K Sg) (hQ'0 : Q' ≠ 0)
    (hNQ : killVarBT top4V R * Q' = pderiv top4V R * P) : False := by
  set A := pderiv top4V R with hA
  have hA0 : A ≠ 0 := pderiv_top4V_ne_zero_of_fullSupport hMA hfull
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hRQ : R * Q' = A * (P + X top4V * Q') := by
    rw [hdec]; linear_combination hNQ
  have hsub : Sg ⊆ nonTop4 := fun v hv h ↦ hSg (h ▸ hv)
  have hprime : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hR0 : R ≠ 0 := hirr.ne_zero
  rcases hprime.dvd_or_dvd ⟨Q', hRQ.symm⟩ with ⟨T, hT⟩ | ⟨T, hT⟩
  · -- `R ∣ ∂_top R`: compare the degrees in the top variable.
    have hT0 : T ≠ 0 := by rintro rfl; rw [mul_zero] at hT; exact hA0 hT
    have h1 := degreeOf_mul_eq (n := top4V) hR0 hT0
    rw [← hT, degreeOf_eq_zero_of_mem_supported (pderiv_top_mem_supported (hMA top4V))
      (fun h ↦ h rfl)] at h1
    exact (mem_vars_iff_degreeOf_ne_zero.mp (hfull top4V)) (by omega)
  · -- `R ∣ P + X_top Q'`: compare the degrees in `σ`.
    have hne : P + X top4V * Q' ≠ 0 := by
      intro h0
      have hk := congrArg killTop h0
      rw [map_add, map_mul, map_zero, killTop_eq_self_of_mem_supported (supported_mono hsub hP)]
        at hk
      have hX : (killTop (X top4V) : MvPolynomial (Vertex 4) K) = 0 := by simp [killTop]
      rw [hX, zero_mul, add_zero] at hk
      rw [hk, zero_add] at h0
      exact hQ'0 ((mul_eq_zero.mp h0).resolve_left (X_ne_zero _))
    have hT0 : T ≠ 0 := by rintro rfl; rw [mul_zero] at hT; exact hne hT
    have hmem : P + X top4V * Q' ∈ supported K (insert top4V Sg) :=
      Subalgebra.add_mem _ (supported_mono (Set.subset_insert _ _) hP)
        (Subalgebra.mul_mem _ (X_mem_supported.mpr (Set.mem_insert _ _))
          (supported_mono (Set.subset_insert _ _) hQ'))
    have h1 := degreeOf_mul_eq (n := σ) hR0 hT0
    rw [← hT, degreeOf_eq_zero_of_mem_supported hmem (by
      rintro (h | h)
      · exact hσt h
      · exact hσ h)] at h1
    exact (mem_vars_iff_degreeOf_ne_zero.mp (hfull σ)) (by omega)

/-- **LO-R3-4 (Theorem C∞).** Let `R` be an `AllDegCandidate` (irreducible, full support,
multiaffine, `Consistent5`) over an infinite field, `S` a set of faces with every `Ψ_i` (`i ∈ S`)
dominant, and `Σ` a set of non-top slots missing a non-top slot `σ`. Then P2'_S for `Σ`
(`InfCommonField`) is false. -/
theorem false_of_infCommonField [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate R) {S : Finset (Fin 5)}
    (hdom : ∀ i ∈ S, InfFaceDominant (polyFn R) i) {Sg : Set (Vertex 4)} (hSg : top4V ∉ Sg)
    {σ : Vertex 4} (hσt : σ ≠ top4V) (hσ : σ ∉ Sg) (hP2 : InfCommonField (polyFn R) S Sg) :
    False := by
  have hMA := hC.multiAffine
  have hA0 : pderiv top4V R ≠ 0 := pderiv_top4V_ne_zero_of_fullSupport hMA hC.fullSupport
  obtain ⟨P, Q', hP, hQ', hQ'0, hNQ⟩ := hP2 (killVarBT top4V R) (pderiv top4V R)
    (killVarBT_top_mem_supported R) (pderiv_top_mem_supported (hMA top4V))
    (fun i hi ↦ by
      by_contra hno
      push Not at hno
      exact hA0 (hdom i hi _ (pderiv_top_mem_supported (hMA top4V)) hno))
    (fun i _ j _ a ha ↦ psiInf_cross_poly hMA hC.consistent ha i j)
  exact false_of_ratio_supported hMA hC.irreducible hC.fullSupport hSg hσt hσ hP hQ' hQ'0 hNQ

/-- **DPV modulo the open inputs at infinity.** A `DoublePoleVanishData` polynomial `Q` does not
exist if, for `R = complementPoly Q`, some set `S` of faces has every `Ψ_i` dominant
(`InfFaceDominant`) and satisfies P2'_S (`InfCommonField`) for a set `Σ` of non-top slots missing a
non-top slot. The implication does not use `r = globalMinOrderBT (dpvCandR h)`; the round expects
the inputs at `r ≥ 3`, where they are certified per 2-jet only. -/
theorem false_of_dpv_infCommonField [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hin : ∃ (S : Finset (Fin 5)) (Sg : Set (Vertex 4)) (σ : Vertex 4),
      top4V ∉ Sg ∧ σ ≠ top4V ∧ σ ∉ Sg ∧
        (∀ i ∈ S, InfFaceDominant (polyFn (complementPoly Q)) i) ∧
        InfCommonField (polyFn (complementPoly Q)) S Sg) : False := by
  obtain ⟨S, Sg, σ, hSg, hσt, hσ, hdom, hP2⟩ := hin
  exact false_of_infCommonField (dpvCandR h) hdom hSg hσt hσ hP2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
