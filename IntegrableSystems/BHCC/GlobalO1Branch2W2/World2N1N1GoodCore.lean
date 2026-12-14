module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic
public import IntegrableSystems.Cube.Basic

/-!
# World II, stratum `(1,1)`, lane L4t: the engine for Lemma 13.2 (`docs/conjectures/o1-branch2-world2.md`, §13.5)

Lemma 13.2 of the dossier says: for the first-order shapes `θ` of §13.3, every polynomial `F` in the
15 inputs of the top solve with `F ∘ M̃_j = F ∘ M̃_{j'}` for all same-group pairs of upper faces
`j, j'` is a polynomial in `y_q`. The dossier certifies the steps by Jacobian ranks. Here the same
steps are proved by explicit one-parameter families ("paths") of 5-cube data. This module has the
shape-independent engine.

* `DepOn F C`: the polynomial `F` depends only on the coordinates in `C`.
* `DenseOn S C`: no nonzero polynomial that depends only on the coordinates in `C` vanishes on `S`.
* `denseOn_insert_img`: `DenseOn (Φ '' G)` grows by one coordinate `u` when through every point of
  `G` there is a path in `G` that keeps the coordinates in `C` and moves `u` through infinitely many
  values.
* `depOn_diff_img` (one elimination step): if `F ∘ Φ = F ∘ Φ'` on `G₀ ⊇ G`, `F` depends only on `C`,
  `Φ '' G` is dense on `C`, and through every point of `G` there is a path in `G₀` that keeps all
  coordinates of `Φ` in `C` except `u`, keeps all coordinates of `Φ'` in `C`, and moves `u`
  through infinitely many values, then `F` does not depend on `u`.
* The first-order data of the dossier: lower face `i` reads `η (lo i v)`, upper face `j` reads
  `η (up j v)` at the vertices of weight `≤ 2` and `θ_{j.succAbove n}` at `lagW3 n` (`mt`). The pole
  shape (r2) is `th2`: `θ_i = φ' η_{qⁱ} + β N_i − c' N_i² / (η_⊥ − ψ' η_{sⁱ} − β' N_i)`.
* Translation paths `shift η W t` (add `t` to the data in `W`), the decidable test `slotFix` for the
  coordinates a translation keeps, and the three ways a translation moves a `θ`-coordinate
  (`th2_shift_image_infinite`).

Everything is kernel-checked; there are no hypotheses beyond those stated.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

open MvPolynomial Function

section Engine

variable {K : Type*} [Field K] {σ : Type*}

/-- The polynomial `F` depends only on the coordinates in `C`. -/
def DepOn (F : MvPolynomial σ K) (C : Set σ) : Prop :=
  ∀ y y' : σ → K, (∀ v ∈ C, y v = y' v) → eval y F = eval y' F

/-- The set `S` is Zariski dense for the polynomials that depend only on the coordinates in `C`. -/
def DenseOn (S : Set (σ → K)) (C : Set σ) : Prop :=
  ∀ H : MvPolynomial σ K, DepOn H C → (∀ y ∈ S, eval y H = 0) → H = 0

theorem DepOn.mono {F : MvPolynomial σ K} {C C' : Set σ} (h : DepOn F C) (hC : C ⊆ C') :
    DepOn F C' :=
  fun y y' hy ↦ h y y' fun v hv ↦ hy v (hC hv)

theorem DenseOn.mono {S : Set (σ → K)} {C C' : Set σ} (h : DenseOn S C') (hC : C ⊆ C') :
    DenseOn S C :=
  fun H hH h0 ↦ h H (hH.mono hC) h0

variable [DecidableEq σ]

/-- The univariate slice of `F` through `y` in the coordinate `u`. -/
def pjSlice (u : σ) (y : σ → K) (F : MvPolynomial σ K) : Polynomial K :=
  aeval (fun w ↦ if w = u then Polynomial.X else Polynomial.C (y w)) F

theorem pjSlice_eval (u : σ) (y : σ → K) (F : MvPolynomial σ K) (s : K) :
    (pjSlice u y F).eval s = eval (update y u s) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [pjSlice]
  | add p q hp hq => simp only [pjSlice, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p w hp =>
    simp only [pjSlice, map_mul, Polynomial.eval_mul, aeval_X, eval_X] at *
    rw [hp]
    congr 1
    by_cases h : w = u
    · subst h; simp
    · simp [h, update_of_ne h]

/-- The substitution `X_u ↦ s`. -/
def pjSubst (u : σ) (s : K) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  aeval (fun w ↦ if w = u then C s else X w) F

theorem eval_pjSubst (u : σ) (s : K) (F : MvPolynomial σ K) (y : σ → K) :
    eval y (pjSubst u s F) = eval (update y u s) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [pjSubst]
  | add p q hp hq => simp only [pjSubst, map_add] at *; rw [hp, hq]
  | mul_X p w hp =>
    simp only [pjSubst, map_mul, aeval_X, eval_X] at *
    rw [hp]
    congr 1
    by_cases h : w = u
    · subst h; simp
    · simp [h, update_of_ne h]

/-- A univariate slice that takes the value `c` infinitely often is constant. -/
theorem slice_const_of_infinite {F : MvPolynomial σ K} {y : σ → K} {u : σ} {c : K}
    (h : {s | eval (update y u s) F = c}.Infinite) (s : K) : eval (update y u s) F = c := by
  have h0 : pjSlice u y F - Polynomial.C c = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine h.mono fun s hs ↦ ?_
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      pjSlice_eval] at hs ⊢
    rw [hs, sub_self]
  have := congrArg (Polynomial.eval s) h0
  rwa [Polynomial.eval_sub, Polynomial.eval_C, pjSlice_eval, Polynomial.eval_zero,
    sub_eq_zero] at this

theorem denseOn_empty [Infinite K] {S : Set (σ → K)} (hS : S.Nonempty) :
    DenseOn S (∅ : Set σ) := by
  intro H hH h0
  obtain ⟨y₀, hy₀⟩ := hS
  apply MvPolynomial.funext
  intro y
  rw [map_zero, hH y y₀ (by simp), h0 y₀ hy₀]

/-- Adding one coordinate to a dense set of coordinates. -/
theorem denseOn_insert [Infinite K] {S : Set (σ → K)} {C : Set σ} {u : σ}
    (hS : DenseOn S C)
    (hfib : ∀ y ∈ S, {s | ∃ y' ∈ S, (∀ v ∈ C, y' v = y v) ∧ y' u = s}.Infinite) :
    DenseOn S (insert u C) := by
  intro H hH h0
  have hsl : ∀ y ∈ S, ∀ s, eval (update y u s) H = 0 := by
    intro y hy
    apply slice_const_of_infinite
    refine (hfib y hy).mono ?_
    rintro s ⟨y', hy', hC, rfl⟩
    show eval (update y u (y' u)) H = 0
    rw [hH (update y u (y' u)) y' ?_, h0 y' hy']
    intro v hv
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [update_of_ne hvu, hC v ((Set.mem_insert_iff.mp hv).resolve_left hvu)]
  have hz : ∀ s, pjSubst u s H = 0 := by
    intro s
    apply hS
    · intro y y' hyy
      rw [eval_pjSubst, eval_pjSubst]
      apply hH
      intro v hv
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [update_of_ne hvu, update_of_ne hvu]
        exact hyy v ((Set.mem_insert_iff.mp hv).resolve_left hvu)
    · intro y hy
      rw [eval_pjSubst]
      exact hsl y hy s
  apply MvPolynomial.funext
  intro y
  have := congrArg (MvPolynomial.eval y) (hz (y u))
  rwa [eval_pjSubst, update_eq_self, map_zero] at this

/-- Removing one coordinate from the dependence set. -/
theorem depOn_diff [Infinite K] {F : MvPolynomial σ K} {C : Set σ} {S : Set (σ → K)} {u : σ}
    (hF : DepOn F C) (hS : DenseOn S C)
    (hinf : ∀ y ∈ S, {s | eval (update y u s) F = eval y F}.Infinite) : DepOn F (C \ {u}) := by
  have key : ∀ s y, eval (update y u s) F = eval y F := by
    intro s
    have hH : pjSubst u s F - F = 0 := by
      apply hS
      · intro y y' hyy
        simp only [map_sub, eval_pjSubst]
        rw [hF (update y u s) (update y' u s) ?_, hF y y' hyy]
        intro v hv
        by_cases h : v = u
        · subst h; simp
        · rw [update_of_ne h, update_of_ne h]; exact hyy v hv
      · intro y hy
        rw [map_sub, eval_pjSubst, slice_const_of_infinite (hinf y hy) s, sub_self]
    intro y
    have := congrArg (MvPolynomial.eval y) hH
    rwa [map_sub, eval_pjSubst, map_zero, sub_eq_zero] at this
  intro y y' hyy
  rw [← key (y' u) y]
  apply hF
  intro v hv
  by_cases h : v = u
  · subst h; simp
  · rw [update_of_ne h]; exact hyy v ⟨hv, h⟩

/-- `denseOn_insert` for the image of a parametrisation, from paths. -/
theorem denseOn_insert_img [Infinite K] {ι : Type*} (Φ : ι → σ → K) (G : Set ι) {C : Set σ}
    {u : σ} (hS : DenseOn (Φ '' G) C)
    (hpath : ∀ e ∈ G, ∃ (p : K → ι) (T : Set K), (∀ t ∈ T, p t ∈ G) ∧
      (∀ t ∈ T, ∀ v ∈ C, Φ (p t) v = Φ e v) ∧ ((fun t ↦ Φ (p t) u) '' T).Infinite) :
    DenseOn (Φ '' G) (insert u C) := by
  apply denseOn_insert hS
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨p, T, hT, hfix, himg⟩ := hpath e he
  exact himg.mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨Φ (p t), ⟨p t, hT t ht, rfl⟩, hfix t ht, rfl⟩)

/-- **One elimination step.** -/
theorem depOn_diff_img [Infinite K] {ι : Type*} (Φ Φ' : ι → σ → K) (G G₀ : Set ι) (hG : G ⊆ G₀)
    {F : MvPolynomial σ K} {C : Set σ} {u : σ} (hF : DepOn F C) (hS : DenseOn (Φ '' G) C)
    (hinv : ∀ e ∈ G₀, eval (Φ e) F = eval (Φ' e) F)
    (hpath : ∀ e ∈ G, ∃ (p : K → ι) (T : Set K), (∀ t ∈ T, p t ∈ G₀) ∧
      (∀ t ∈ T, ∀ v ∈ C, v ≠ u → Φ (p t) v = Φ e v) ∧
      (∀ t ∈ T, ∀ v ∈ C, Φ' (p t) v = Φ' e v) ∧ ((fun t ↦ Φ (p t) u) '' T).Infinite) :
    DepOn F (C \ {u}) := by
  apply depOn_diff hF hS
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨p, T, hT, hfix, hfix', himg⟩ := hpath e he
  refine himg.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  show eval (update (Φ e) u (Φ (p t) u)) F = eval (Φ e) F
  rw [hF (update (Φ e) u (Φ (p t) u)) (Φ (p t)) ?_, hinv (p t) (hT t ht),
    hF (Φ' (p t)) (Φ' e) (hfix' t ht), ← hinv e (hG he)]
  intro v hv
  by_cases h : v = u
  · subst h; simp
  · rw [update_of_ne h, hfix t ht v hv h]

end Engine

section Values

variable {K : Type*} [Field K]

/-- Finitely many values on an infinite set force a nonzero polynomial to vanish infinitely
often: the fibre version. -/
theorem infinite_image_of_fiberPoly {T : Set K} (hT : T.Infinite) (f : K → K)
    (P : K → Polynomial K) (hP : ∀ z, P z ≠ 0) (hfib : ∀ t ∈ T, (P (f t)).eval t = 0) :
    (f '' T).Infinite := by
  intro hfin
  apply hT
  refine (hfin.biUnion fun z _ ↦ Polynomial.finite_setOfPred_isRoot (hP z)).subset ?_
  intro t ht
  exact Set.mem_iUnion₂.mpr ⟨f t, ⟨t, ht, rfl⟩, hfib t ht⟩

theorem infinite_setOf_eval_ne [Infinite K] {q : Polynomial K} (hq : q ≠ 0) :
    {t | q.eval t ≠ 0}.Infinite := by
  have h := (Polynomial.finite_setOfPred_isRoot hq).infinite_compl
  simpa [Set.compl_ofPred, Polynomial.IsRoot] using h

end Values

section Shape

variable {K : Type*} [Field K]

abbrev V4 := Cube.Vertex 4
abbrev V5 := Cube.Vertex 5

/-- Lower face `i` of the 5-cube, as a 4-cube. -/
def lo (i : Fin 5) (v : V4) : V5 := Fin.insertNth i false v
/-- Upper face `j` of the 5-cube, as a 4-cube. -/
def up (j : Fin 5) (v : V4) : V5 := Fin.insertNth j true v
def bot5 : V5 := fun _ ↦ false
def top4 : V4 := fun _ ↦ true
/-- The coordinate where a weight-3 vertex is `false`. -/
def lagIdx (v : V4) : Fin 4 :=
  if v 0 = false then 0 else if v 1 = false then 1 else if v 2 = false then 2 else 3

/-- The first-order input of upper face `j` (`M̃_j` of the dossier): the datum `dat e (up j v)` at
the vertices of weight `≤ 2`, `θ_{j.succAbove n}` at `lagW3 n`, and `0` at the top. -/
def mt {ι : Type*} (dat : ι → V5 → K) (θ : Fin 5 → ι → K) (j : Fin 5) (e : ι) (v : V4) : K :=
  if v = top4 then 0 else if Cube.weight v = 3 then θ (j.succAbove (lagIdx v)) e
  else dat e (up j v)

theorem mt_of_wt3 {ι : Type*} (dat : ι → V5 → K) (θ : Fin 5 → ι → K) (j : Fin 5) (e : ι)
    {v : V4} (h1 : v ≠ top4) (h2 : Cube.weight v = 3) {i : Fin 5}
    (hi : j.succAbove (lagIdx v) = i) : mt dat θ j e v = θ i e := by
  rw [mt, if_neg h1, if_pos h2, hi]

theorem mt_of_dat {ι : Type*} (dat : ι → V5 → K) (θ : Fin 5 → ι → K) (j : Fin 5) (e : ι)
    {v : V4} (h1 : v ≠ top4) (h2 : Cube.weight v ≠ 3) : mt dat θ j e v = dat e (up j v) := by
  rw [mt, if_neg h1, if_neg h2]

/-- The vertices of a pair `(n₀, n₀')`: `q = lagW3 n₀`, `s = singV n₀'` and the two weight-2
vertices `v₁, v₂` with `v n₀ = 0`, `v n₀' = 1`. -/
structure PJV where
  q : V4
  s : V4
  v1 : V4
  v2 : V4

/-- The parameters of the pole shape (r2). -/
structure R2Par (K : Type*) where
  phi : K
  beta : K
  c : K
  psi : K
  beta' : K

variable (V : PJV) (P : R2Par K)

def nn2 (i : Fin 5) (η : V5 → K) : K := η (lo i V.v1) - η (lo i V.v2)
def ee2 (i : Fin 5) (η : V5 → K) : K := η bot5 - P.psi * η (lo i V.s)
def den2 (i : Fin 5) (η : V5 → K) : K := ee2 V P i η - P.beta' * nn2 V i η
/-- The pole shape (r2) of the dossier, §13.3. -/
def th2 (i : Fin 5) (η : V5 → K) : K :=
  P.phi * η (lo i V.q) + P.beta * nn2 V i η - P.c * nn2 V i η ^ 2 / den2 V P i η

/-- The data where every lower solve is defined. -/
def good2 : Set (V5 → K) := {η | ∀ i, den2 V P i η ≠ 0}

/-- The first-order input of upper face `j` for the pole shape. -/
def phi2 (j : Fin 5) (η : V5 → K) : V4 → K := mt (fun e ↦ e) (th2 V P) j η

/-- Translation of the data in `W` by `t`. -/
def shift {ι : Type*} [DecidableEq ι] (η : ι → K) (W : Finset ι) (t : K) : ι → K :=
  fun a ↦ η a + if a ∈ W then t else 0

theorem shift_of_not_mem {ι : Type*} [DecidableEq ι] (η : ι → K) {W : Finset ι} (t : K) {a : ι}
    (h : a ∉ W) : shift η W t a = η a := by simp [shift, h]

theorem shift_of_mem {ι : Type*} [DecidableEq ι] (η : ι → K) {W : Finset ι} (t : K) {a : ι}
    (h : a ∈ W) : shift η W t a = η a + t := by simp [shift, h]

/-- The features of `θ_i` (the data it reads) are kept by the translation `W`. -/
def featFree (i : Fin 5) (W : Finset V5) : Prop :=
  lo i V.q ∉ W ∧ (lo i V.v1 ∈ W ↔ lo i V.v2 ∈ W) ∧ bot5 ∉ W ∧ lo i V.s ∉ W

instance (i : Fin 5) (W : Finset V5) : Decidable (featFree V i W) := by
  unfold featFree; infer_instance

/-- Coordinate `v` of upper face `j` is kept by the translation `W`. -/
def slotFix (j : Fin 5) (W : Finset V5) (v : V4) : Prop :=
  if v = top4 then True else if Cube.weight v = 3 then featFree V (j.succAbove (lagIdx v)) W
  else up j v ∉ W

instance (j : Fin 5) (W : Finset V5) (v : V4) : Decidable (slotFix V j W v) := by
  unfold slotFix; infer_instance

theorem nn2_shift_of_featFree {i : Fin 5} {W : Finset V5} (h : featFree V i W) (η : V5 → K)
    (t : K) : nn2 V i (shift η W t) = nn2 V i η := by
  obtain ⟨-, h12, -, -⟩ := h
  unfold nn2 shift
  by_cases h1 : lo i V.v1 ∈ W
  · simp [h1, h12.mp h1]
  · simp [h1, (not_congr h12).mp h1]

theorem den2_shift_of_featFree {i : Fin 5} {W : Finset V5} (h : featFree V i W) (η : V5 → K)
    (t : K) : den2 V P i (shift η W t) = den2 V P i η := by
  have hn := nn2_shift_of_featFree V h η t
  obtain ⟨-, -, hb, hs⟩ := h
  unfold den2 ee2
  rw [hn, shift_of_not_mem η t hb, shift_of_not_mem η t hs]

theorem th2_shift_of_featFree {i : Fin 5} {W : Finset V5} (h : featFree V i W) (η : V5 → K)
    (t : K) : th2 V P i (shift η W t) = th2 V P i η := by
  have hn := nn2_shift_of_featFree V h η t
  have hd := den2_shift_of_featFree V P h η t
  obtain ⟨hq, -, -, -⟩ := h
  unfold th2
  rw [hn, hd, shift_of_not_mem η t hq]

theorem phi2_shift_of_slotFix {j : Fin 5} {W : Finset V5} {v : V4} (h : slotFix V j W v)
    (η : V5 → K) (t : K) : phi2 V P j (shift η W t) v = phi2 V P j η v := by
  unfold slotFix at h
  unfold phi2 mt
  split_ifs at h ⊢ with h1 h2
  · rfl
  · exact th2_shift_of_featFree V P h η t
  · exact shift_of_not_mem η t h

/-- The ways a translation moves a coordinate: a datum, or `θ_i` through its weight-3 datum
alone, through `η_⊥` alone, through `η_{sⁱ}` alone, or through exactly one end of `N_i`. -/
def moveTh (i : Fin 5) (W : Finset V5) : Prop :=
  (lo i V.q ∈ W ∧ lo i V.v1 ∉ W ∧ lo i V.v2 ∉ W ∧ bot5 ∉ W ∧ lo i V.s ∉ W) ∨
  (lo i V.q ∉ W ∧ lo i V.v1 ∉ W ∧ lo i V.v2 ∉ W ∧ bot5 ∈ W ∧ lo i V.s ∉ W) ∨
  (lo i V.q ∉ W ∧ lo i V.v1 ∉ W ∧ lo i V.v2 ∉ W ∧ bot5 ∉ W ∧ lo i V.s ∈ W) ∨
  (lo i V.q ∉ W ∧ (lo i V.v1 ∈ W ↔ lo i V.v2 ∉ W) ∧ bot5 ∉ W ∧ lo i V.s ∉ W)

instance (i : Fin 5) (W : Finset V5) : Decidable (moveTh V i W) := by
  unfold moveTh
  exact instDecidableOr (dp := instDecidableAnd) (dq := instDecidableOr (dp := instDecidableAnd)
    (dq := instDecidableOr (dp := instDecidableAnd) (dq := instDecidableAnd)))

/-- The coordinate `v` of upper face `j` is moved by the translation `W`. -/
def moveOK (j : Fin 5) (W : Finset V5) (v : V4) : Prop :=
  v ≠ top4 ∧ ((Cube.weight v = 3 ∧ moveTh V (j.succAbove (lagIdx v)) W) ∨
    (Cube.weight v ≠ 3 ∧ up j v ∈ W))

instance (j : Fin 5) (W : Finset V5) (v : V4) : Decidable (moveOK V j W v) := by
  unfold moveOK; infer_instance

/-- An injective function has infinite image on an infinite set. -/
theorem image_infinite_of_inj {T : Set K} (hT : T.Infinite) {f : K → K}
    (hf : ∀ t₁ ∈ T, ∀ t₂ ∈ T, f t₁ = f t₂ → t₁ = t₂) : (f '' T).Infinite :=
  hT.image fun _ h₁ _ h₂ h ↦ hf _ h₁ _ h₂ h

/-- `θ` through `N` alone: `t ↦ A + β N(t) − c' N(t)² / (E − β' N(t))`, `N(t) = N₀ + e t`,
`e ≠ 0`, takes infinitely many values. -/
theorem image_infinite_nShape [CharZero K] {T : Set K} (hT : T.Infinite) (A β c E β' N₀ e : K)
    (hc : c ≠ 0) (hE : E ≠ 0) (he : e ≠ 0) (hTd : ∀ t ∈ T, E - β' * (N₀ + e * t) ≠ 0) :
    ((fun t ↦ A + β * (N₀ + e * t) - c * (N₀ + e * t) ^ 2 / (E - β' * (N₀ + e * t))) ''
      T).Infinite := by
  let Nt : Polynomial K := Polynomial.C N₀ + Polynomial.C e * Polynomial.X
  let Pz : K → Polynomial K := fun z ↦
    (Polynomial.C (A - z) + Polynomial.C β * Nt) * (Polynomial.C E - Polynomial.C β' * Nt) -
      Polynomial.C c * Nt ^ 2
  have hPev : ∀ z t, (Pz z).eval t =
      (A - z + β * (N₀ + e * t)) * (E - β' * (N₀ + e * t)) - c * (N₀ + e * t) ^ 2 := by
    intro z t; simp [Pz, Nt]
  refine infinite_image_of_fiberPoly hT _ Pz (fun z hz ↦ ?_) (fun t ht ↦ ?_)
  · have hN : ∀ n : K, (A - z + β * n) * (E - β' * n) - c * n ^ 2 = 0 := by
      intro n
      have := congrArg (Polynomial.eval ((n - N₀) / e)) hz
      rw [hPev, Polynomial.eval_zero] at this
      have hn : N₀ + e * ((n - N₀) / e) = n := by field_simp; ring
      rwa [hn] at this
    have h0 := hN 0
    have h1 := hN 1
    have h2 := hN (-1)
    have hz : A - z = 0 := by
      have : (A - z) * E = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_right hE
    have hb : β * E = 0 := by linear_combination (h1 - h2) / 2 + β' * hz
    have hβ : β = 0 := (mul_eq_zero.mp hb).resolve_right hE
    apply hc
    linear_combination -h1 + hz * (E - β') + hβ * (E - β')
  · rw [hPev]
    have hd := hTd t ht
    generalize N₀ + e * t = N at hd ⊢
    generalize hD : E - β' * N = D at hd ⊢
    rw [show A - (A + β * N - c * N ^ 2 / D) + β * N = c * N ^ 2 / D by ring,
      div_mul_cancel₀ _ hd, sub_self]

/-- `θ` through the denominator alone: `t ↦ A − c' N² / (D₀ + δ t)` is injective. -/
theorem image_infinite_dShape {T : Set K} (hT : T.Infinite) (A c N D₀ δ : K) (hc : c ≠ 0)
    (hN : N ≠ 0) (hδ : δ ≠ 0) (hTd : ∀ t ∈ T, D₀ + δ * t ≠ 0) :
    ((fun t ↦ A - c * N ^ 2 / (D₀ + δ * t)) '' T).Infinite := by
  refine image_infinite_of_inj hT fun t₁ h₁ t₂ h₂ h ↦ ?_
  have hd₁ := hTd t₁ h₁
  have hd₂ := hTd t₂ h₂
  have h' : c * N ^ 2 / (D₀ + δ * t₁) = c * N ^ 2 / (D₀ + δ * t₂) := by
    simpa using h
  rw [div_eq_div_iff hd₁ hd₂] at h'
  have hcN : c * N ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 hN)
  have : c * N ^ 2 * (δ * (t₂ - t₁)) = 0 := by linear_combination h'
  have := (mul_eq_zero.mp this).resolve_left hcN
  have := (mul_eq_zero.mp this).resolve_left hδ
  linear_combination -this


/-! ### Polynomial forms, translations as polynomials in `t`, and moved coordinates -/

def nnP (i : Fin 5) : MvPolynomial V5 K := X (lo i V.v1) - X (lo i V.v2)
def eeP (i : Fin 5) : MvPolynomial V5 K := X bot5 - C P.psi * X (lo i V.s)
def denP (i : Fin 5) : MvPolynomial V5 K := eeP V P i - C P.beta' * nnP V i

@[simp] theorem eval_nnP (i : Fin 5) (η : V5 → K) : eval η (nnP V i) = nn2 V i η := by
  simp [nnP, nn2]
@[simp] theorem eval_eeP (i : Fin 5) (η : V5 → K) : eval η (eeP V P i) = ee2 V P i η := by
  simp [eeP, ee2]
@[simp] theorem eval_denP (i : Fin 5) (η : V5 → K) : eval η (denP V P i) = den2 V P i η := by
  simp [denP, den2]

/-- `t ↦ eval (shift η W t) M` as a polynomial in `t`. -/
def shiftPoly {ι : Type*} [DecidableEq ι] (η : ι → K) (W : Finset ι) (M : MvPolynomial ι K) :
    Polynomial K :=
  aeval (fun a ↦ Polynomial.C (η a) + if a ∈ W then Polynomial.X else 0) M

theorem shiftPoly_eval {ι : Type*} [DecidableEq ι] (η : ι → K) (W : Finset ι)
    (M : MvPolynomial ι K) (t : K) : (shiftPoly η W M).eval t = eval (shift η W t) M := by
  induction M using MvPolynomial.induction_on with
  | C c => simp [shiftPoly]
  | add p q hp hq => simp only [shiftPoly, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p w hp =>
    simp only [shiftPoly, map_mul, Polynomial.eval_mul, aeval_X, eval_X] at *
    rw [hp]
    congr 1
    by_cases h : w ∈ W <;> simp [shift, h]

theorem shift_zero {ι : Type*} [DecidableEq ι] (η : ι → K) (W : Finset ι) : shift η W 0 = η := by
  funext a; simp [shift]

/-- The parameters of a translation path that stay in `{M ≠ 0}`: infinitely many. -/
theorem infinite_shift_good [Infinite K] {ι : Type*} [DecidableEq ι] (η : ι → K) (W : Finset ι)
    (M : MvPolynomial ι K) (hη : eval η M ≠ 0) : {t | eval (shift η W t) M ≠ 0}.Infinite := by
  have hq : shiftPoly η W M ≠ 0 := by
    intro h0
    apply hη
    have := congrArg (Polynomial.eval 0) h0
    rwa [shiftPoly_eval, shift_zero, Polynomial.eval_zero] at this
  simpa only [shiftPoly_eval] using infinite_setOf_eval_ne hq

/-- **A translation moves a coordinate through infinitely many values** (`moveOK`). -/
theorem phi2_shift_image_infinite [CharZero K] (hφ : P.phi ≠ 0) (hc : P.c ≠ 0) (hψ : P.psi ≠ 0)
    {j : Fin 5} {W : Finset V5} {u : V4} (hmv : moveOK V j W u) (η : V5 → K)
    (hη : ∀ i, nn2 V i η ≠ 0 ∧ ee2 V P i η ≠ 0) {T : Set K} (hT : T.Infinite)
    (hTd : ∀ t ∈ T, ∀ i, den2 V P i (shift η W t) ≠ 0) :
    ((fun t ↦ phi2 V P j (shift η W t) u) '' T).Infinite := by
  obtain ⟨hu, hmv⟩ := hmv
  rcases hmv with ⟨hw, hmv⟩ | ⟨hw, hmv⟩
  · unfold moveTh at hmv
    set i := j.succAbove (lagIdx u) with hi
    have hphi : ∀ t, phi2 V P j (shift η W t) u = th2 V P i (shift η W t) := fun t ↦
      mt_of_wt3 _ _ j _ hu hw hi.symm
    simp only [hphi]
    have hTd' : ∀ t ∈ T, den2 V P i (shift η W t) ≠ 0 := fun t ht ↦ hTd t ht i
    rcases hmv with ⟨hq, h1, h2, hb, hs⟩ | ⟨hq, h1, h2, hb, hs⟩ | ⟨hq, h1, h2, hb, hs⟩ |
      ⟨hq, h12, hb, hs⟩
    · -- through the weight-3 datum: `θ + φ' t`
      refine image_infinite_of_inj hT fun t₁ _ t₂ _ h ↦ ?_
      have hN : ∀ t, nn2 V i (shift η W t) = nn2 V i η := fun t ↦ by
        simp [nn2, shift, h1, h2]
      have hD : ∀ t, den2 V P i (shift η W t) = den2 V P i η := fun t ↦ by
        simp [den2, ee2, nn2, shift, h1, h2, hb, hs]
      simp only [th2, hN, hD, shift_of_mem η _ hq] at h
      have : P.phi * (t₁ - t₂) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hφ)
    · -- through `η_⊥`
      have hN : ∀ t, nn2 V i (shift η W t) = nn2 V i η := fun t ↦ by
        simp [nn2, shift, h1, h2]
      have hD : ∀ t, den2 V P i (shift η W t) = den2 V P i η + 1 * t := fun t ↦ by
        simp [den2, ee2, nn2, shift, h1, h2, hb, hs]; ring
      have key := image_infinite_dShape hT (P.phi * η (lo i V.q) + P.beta * nn2 V i η) P.c
        (nn2 V i η) (den2 V P i η) 1 hc (hη i).1 one_ne_zero
        (fun t ht ↦ by rw [← hD]; exact hTd' t ht)
      refine key.mono (Set.image_subset_iff.mpr fun t ht ↦ ⟨t, ht, ?_⟩)
      simp only [th2, hN, hD, shift_of_not_mem η _ hq]
    · -- through `η_{sⁱ}`
      have hN : ∀ t, nn2 V i (shift η W t) = nn2 V i η := fun t ↦ by
        simp [nn2, shift, h1, h2]
      have hD : ∀ t, den2 V P i (shift η W t) = den2 V P i η + (-P.psi) * t := fun t ↦ by
        simp [den2, ee2, nn2, shift, h1, h2, hb, hs]; ring
      have key := image_infinite_dShape hT (P.phi * η (lo i V.q) + P.beta * nn2 V i η) P.c
        (nn2 V i η) (den2 V P i η) (-P.psi) hc (hη i).1 (neg_ne_zero.mpr hψ)
        (fun t ht ↦ by rw [← hD]; exact hTd' t ht)
      refine key.mono (Set.image_subset_iff.mpr fun t ht ↦ ⟨t, ht, ?_⟩)
      simp only [th2, hN, hD, shift_of_not_mem η _ hq]
    · -- through one end of `N_i`
      have hE : ∀ t, ee2 V P i (shift η W t) = ee2 V P i η := fun t ↦ by
        simp [ee2, shift, hb, hs]
      obtain ⟨e, he, hN⟩ : ∃ e : K, e ≠ 0 ∧ ∀ t, nn2 V i (shift η W t) = nn2 V i η + e * t := by
        by_cases h1 : lo i V.v1 ∈ W
        · have h2 : lo i V.v2 ∉ W := h12.mp h1
          exact ⟨1, one_ne_zero, fun t ↦ by simp [nn2, shift, h1, h2]; ring⟩
        · have h2 : lo i V.v2 ∈ W := by tauto
          exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun t ↦ by simp [nn2, shift, h1, h2]; ring⟩
      have hD : ∀ t, den2 V P i (shift η W t) =
          ee2 V P i η - P.beta' * (nn2 V i η + e * t) := fun t ↦ by
        rw [den2, hE, hN]
      have key := image_infinite_nShape hT (P.phi * η (lo i V.q)) P.beta P.c (ee2 V P i η)
        P.beta' (nn2 V i η) e hc (hη i).2 he (fun t ht ↦ by rw [← hD]; exact hTd' t ht)
      refine key.mono (Set.image_subset_iff.mpr fun t ht ↦ ⟨t, ht, ?_⟩)
      simp only [th2, hN, hD, shift_of_not_mem η _ hq]
  · have hphi : ∀ t, phi2 V P j (shift η W t) u = η (up j u) + t := fun t ↦ by
      rw [phi2, mt_of_dat _ _ j _ hu hw, shift_of_mem η t hmv]
    simp only [hphi]
    exact image_infinite_of_inj hT fun t₁ _ t₂ _ h ↦ by simpa using h

/-! ### Packaged steps for translation paths -/

/-- The vertex of the 4-cube with the coordinates in `l` equal to `true`. -/
def vx4 (l : List (Fin 4)) : V4 := fun m ↦ decide (m ∈ l)
/-- The vertex of the 5-cube with the coordinates in `l` equal to `true`. -/
def vx5 (l : List (Fin 5)) : V5 := fun m ↦ decide (m ∈ l)

/-- Inserting a coordinate moved by a translation. -/
theorem dense_insert_shift [Infinite K] [CharZero K] (hφ : P.phi ≠ 0) (hc : P.c ≠ 0)
    (hψ : P.psi ≠ 0) (M : MvPolynomial V5 K)
    (hM : ∀ η, eval η M ≠ 0 → ∀ i, nn2 V i η ≠ 0 ∧ ee2 V P i η ≠ 0 ∧ den2 V P i η ≠ 0)
    {j : Fin 5} {C : Finset V4} {u : V4} (W : Finset V5)
    (hS : DenseOn (phi2 V P j '' {η | eval η M ≠ 0}) (C : Set V4))
    (hfix : ∀ v ∈ C, slotFix V j W v) (hmv : moveOK V j W u) :
    DenseOn (phi2 V P j '' {η | eval η M ≠ 0}) ((insert u C : Finset V4) : Set V4) := by
  rw [Finset.coe_insert]
  refine denseOn_insert_img _ _ hS fun η hη ↦ ⟨shift η W, {t | eval (shift η W t) M ≠ 0},
    fun t ht ↦ ht, fun t _ v hv ↦ phi2_shift_of_slotFix V P (hfix v hv) η t, ?_⟩
  exact phi2_shift_image_infinite V P hφ hc hψ hmv η (fun i ↦ ⟨(hM η hη i).1, (hM η hη i).2.1⟩)
    (infinite_shift_good η W M hη) fun t ht i ↦ (hM _ ht i).2.2

/-- Removing a coordinate moved by a translation (one elimination step). -/
theorem depOn_erase_shift [Infinite K] [CharZero K] (hφ : P.phi ≠ 0) (hc : P.c ≠ 0)
    (hψ : P.psi ≠ 0) (M : MvPolynomial V5 K)
    (hM : ∀ η, eval η M ≠ 0 → ∀ i, nn2 V i η ≠ 0 ∧ ee2 V P i η ≠ 0 ∧ den2 V P i η ≠ 0)
    (G₀ : Set (V5 → K)) (hMG : ∀ η, eval η M ≠ 0 → η ∈ G₀)
    {j j' : Fin 5} {F : MvPolynomial V4 K} {C : Finset V4} {u : V4} (W : Finset V5)
    (hF : DepOn F (C : Set V4)) (hS : DenseOn (phi2 V P j '' {η | eval η M ≠ 0}) (C : Set V4))
    (hinv : ∀ η ∈ G₀, eval (phi2 V P j η) F = eval (phi2 V P j' η) F)
    (hfix : ∀ v ∈ C, v ≠ u → slotFix V j W v) (hfix' : ∀ v ∈ C, slotFix V j' W v)
    (hmv : moveOK V j W u) : DepOn F ((C.erase u : Finset V4) : Set V4) := by
  rw [Finset.coe_erase]
  refine depOn_diff_img _ _ {η | eval η M ≠ 0} G₀ (fun η hη ↦ hMG η hη) hF hS hinv
    fun η hη ↦ ⟨shift η W, {t | eval (shift η W t) M ≠ 0}, fun t ht ↦ hMG _ ht,
      fun t _ v hv hvu ↦ phi2_shift_of_slotFix V P (hfix v hv hvu) η t,
      fun t _ v hv ↦ phi2_shift_of_slotFix V P (hfix' v hv) η t, ?_⟩
  exact phi2_shift_image_infinite V P hφ hc hψ hmv η (fun i ↦ ⟨(hM η hη i).1, (hM η hη i).2.1⟩)
    (infinite_shift_good η W M hη) fun t ht i ↦ (hM _ ht i).2.2

end Shape

end PoleJetGood

end IntegrableSystems.BHCC.GlobalO1Branch2W2
