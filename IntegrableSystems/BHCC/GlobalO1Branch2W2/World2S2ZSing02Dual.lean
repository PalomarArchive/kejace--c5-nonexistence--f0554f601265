/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Dual

/-!
# The three `hS2Z` kills in dual form (`World2S2ZSing02Dual`)

`SingData.hS2Z : S2ZClosureBlockedPerturbed Q` gives, at a nondegenerate layered base point and for
every set `S` of onto faces, three exclusions on `kerImgClosure S Q (layB x)`:
* **K1**: the closure is not full (`false_of_s03_noInv`, `World2S2ZSing03Dual`);
* **K2**: the closure does not contain `v^⊥` for a covector `v` that is nonzero at every non-top slot;
* **K3**: the closure does not contain every `w` that vanishes on a set `U_same` of slots whose lifts
  agree across `S` (with `U_same` not all fifteen slots).

This file states K2 and K3 for any onto set `S` and any face-independent gradient `ν`, in the dual
form of `World2S2ZSing03Dual` (invariant sets of covectors), so that the cells `{0,2}`, `{0,1}`,
`{1,2}` can use them.

* `s03_mem_closure_of_dual`: if every covector of every invariant set has a property `P`, every
  vector annihilated by all `P`-covectors lies in the closure (the common core of K1, K2, K3).
* `DualSuppInv S ν Us`: every invariant covector is supported on the rows `Us`.
  `s03_supp_of_dualSuppInv`: then the closure contains every `w` vanishing on `Us`.
* `false_of_sing_sameLift` (closure form) and `false_of_sing_sameLift_dual` (dual form): **K3**.
* `DualLineInv S ν v`: every invariant covector is a multiple of `v`.
  `false_of_sing_line` and `false_of_sing_line_dual`: **K2**.
* `uSameRows S`: the rows whose lifts agree across `S` (the largest `U_same(S)`);
  `mem_uSameRows_iff`: `r ∈ uSameRows S` iff `v4Low r` has entry `1` at every `k` with
  `i ≤ k < j` for `i, j ∈ S` (Lemma 3 of round `20261207-O1-sing02-close`).
* `SingKill S ν`: the faces of `S` are onto and K1 or K3 holds; `false_of_singKill`;
  `singKill_smul`: invariance under `ν ↦ t • ν`, `t ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### The common core -/

/-- **Closure membership from a property of invariant covectors.** If every covector of every
invariant set of the faces `S` has the property `P`, then every vector `y` annihilated by all
covectors with `P` lies in `kerImgClosure S Q b`. -/
theorem s03_mem_closure_of_dual {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {P : (Fin 15 → K) → Prop} (hP : ∀ W : Set (Fin 15 → K), S03DualInv S ν W → ∀ U ∈ W, P U)
    (y : Fin 15 → K) (hy : ∀ U : Fin 15 → K, P U → ∑ r : Fin 15, U r * y r = 0) :
    embedV4 y ∈ kerImgClosure S Q b := by
  classical
  set E := kerImgClosure S Q b
  let E15 : Submodule K (Fin 15 → K) :=
    { carrier := {w | embedV4 w ∈ E}
      zero_mem' := by change embedV4 0 ∈ E; rw [embedV4_zero]; exact E.zero_mem
      add_mem' := fun {u w} hu hw ↦ by
        change embedV4 (u + w) ∈ E; rw [embedV4_add]; exact E.add_mem hu hw
      smul_mem' := fun α {w} hw ↦ by
        change embedV4 (α • w) ∈ E; rw [embedV4_smul]; exact E.smul_mem α hw }
  have hE15 (w : Fin 15 → K) : w ∈ E15 ↔ embedV4 w ∈ E := Iff.rfl
  let W : Set (Fin 15 → K) := {U | ∀ w ∈ E15, ∑ r : Fin 15, U r * w r = 0}
  have hmemE (z : Fin 15 → K) (hz : ∀ U ∈ W, ∑ r : Fin 15, U r * z r = 0) : z ∈ E15 := by
    by_contra hne
    obtain ⟨U, hU, hUz⟩ := s03_exists_covector hne
    exact hUz (hz U hU)
  have hinv : S03DualInv S ν W := by
    intro i hi j hj x hx U hU
    have hj15 : tauMat (fun _ ↦ ν) j *ᵥ x ∈ E15 :=
      hmemE _ fun U' hU' ↦ by rw [← s03Pair_eq_dot]; exact hx U' hU'
    have hjE : tauUp Q b (embedV5 x) j ∈ E := by
      rw [s03_tauUp_embedV5 hG]; exact (hE15 _).mp hj15
    have hiE : tauUp Q b (embedV5 x) i ∈ E := by
      obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hjE
      refine mem_kerImgClosure_iff.mpr ⟨n + 1, ?_⟩
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨embedV5 x, hn, rfl⟩))))
    rw [s03_tauUp_embedV5 hG] at hiE
    rw [s03Pair_eq_dot]
    exact hU _ ((hE15 _).mpr hiE)
  exact (hE15 y).mp (hmemE y fun U hU ↦ hy U (hP W hinv U hU))

/-- A covector with fifteen zero entries is zero. -/
theorem s02_eq_zero_of (U : Fin 15 → K)
    (h0 : U 0 = 0) (h1 : U 1 = 0) (h2 : U 2 = 0) (h3 : U 3 = 0) (h4 : U 4 = 0) (h5 : U 5 = 0)
    (h6 : U 6 = 0) (h7 : U 7 = 0) (h8 : U 8 = 0) (h9 : U 9 = 0) (h10 : U 10 = 0)
    (h11 : U 11 = 0) (h12 : U 12 = 0) (h13 : U 13 = 0) (h14 : U 14 = 0) : U = 0 := by
  funext r
  fin_cases r <;> assumption

/-! ### K3: invariant covectors supported on `U_same` -/

/-- Every covector of every invariant set of the faces `S` vanishes off the rows `Us`. -/
def DualSuppInv (S : Finset (Fin 5)) (ν : Fin 15 → K) (Us : Finset (Fin 15)) : Prop :=
  ∀ W : Set (Fin 15 → K), S03DualInv S ν W → ∀ U ∈ W, ∀ r ∉ Us, U r = 0

/-- A full closure (K1) gives the support property for every set of rows. -/
theorem dualSuppInv_of_noInv {S : Finset (Fin 5)} {ν : Fin 15 → K} (h : S03NoInv S ν)
    (Us : Finset (Fin 15)) : DualSuppInv S ν Us := fun W hW U hU r _ ↦ by
  rw [h W hW U hU]; rfl

/-- The support property, row by row: a covector `U` with `U r = 0` (or `r ∈ Us`) for each of
the fifteen rows vanishes off `Us`. -/
theorem s03_supp_of (Us : Finset (Fin 15)) (U : Fin 15 → K)
    (h0 : 0 ∈ Us ∨ U 0 = 0) (h1 : 1 ∈ Us ∨ U 1 = 0) (h2 : 2 ∈ Us ∨ U 2 = 0)
    (h3 : 3 ∈ Us ∨ U 3 = 0) (h4 : 4 ∈ Us ∨ U 4 = 0) (h5 : 5 ∈ Us ∨ U 5 = 0)
    (h6 : 6 ∈ Us ∨ U 6 = 0) (h7 : 7 ∈ Us ∨ U 7 = 0) (h8 : 8 ∈ Us ∨ U 8 = 0)
    (h9 : 9 ∈ Us ∨ U 9 = 0) (h10 : 10 ∈ Us ∨ U 10 = 0) (h11 : 11 ∈ Us ∨ U 11 = 0)
    (h12 : 12 ∈ Us ∨ U 12 = 0) (h13 : 13 ∈ Us ∨ U 13 = 0) (h14 : 14 ∈ Us ∨ U 14 = 0) :
    ∀ r ∉ Us, U r = 0 := by
  intro r hr
  fin_cases r
  exacts [h0.resolve_left hr, h1.resolve_left hr, h2.resolve_left hr, h3.resolve_left hr,
    h4.resolve_left hr, h5.resolve_left hr, h6.resolve_left hr, h7.resolve_left hr,
    h8.resolve_left hr, h9.resolve_left hr, h10.resolve_left hr, h11.resolve_left hr,
    h12.resolve_left hr, h13.resolve_left hr, h14.resolve_left hr]

/-- **The closure contains every vector vanishing on `Us`** when every invariant covector is
supported on `Us`. -/
theorem s03_supp_of_dualSuppInv {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {Us : Finset (Fin 15)} (h : DualSuppInv S ν Us) :
    ∀ w : Vertex 4 → K, w top4V = 0 → (∀ r ∈ Us, w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q b := by
  intro w hw hUs
  have := s03_mem_closure_of_dual hG (P := fun U ↦ ∀ r ∉ Us, U r = 0) h (restrictV4 w)
    fun U hU ↦ Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : r ∈ Us
      · simp [restrictV4, hUs r hr]
      · simp [hU r hr]
  rwa [embedV4_restrictV4 hw] at this

/-- **K3, closure form.** At a nondegenerate layered base point, for a set `S` of onto faces, the
closure cannot contain every `w` vanishing on a set `Us` of rows whose lifts agree across `S`,
when some row `r₀` lies outside `Us`. -/
theorem false_of_sing_sameLift {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q) {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {S : Finset (Fin 5)}
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (Us : Finset (Fin 15)) (r₀ : Fin 15) (hr₀ : r₀ ∉ Us)
    (hsame : ∀ r ∈ Us, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r))
    (hcl : ∀ w : Vertex 4 → K, w top4V = 0 → (∀ r ∈ Us, w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) : False := by
  classical
  refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S hSURJ ⟨Us.image v4Low, v4Low r₀, ?_, v4Low_ne_top r₀,
    fun hm ↦ hr₀ ?_, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
  · rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
    exact v4Low_injective heq ▸ hr
  · intro u hu i hi j hj
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    exact hsame r hr i hi j hj
  · intro w hw hUs
    exact hcl w hw fun r hr ↦ hUs _ (Finset.mem_image_of_mem v4Low hr)

/-- **K3, dual form.** For a face-independent gradient `ν`: if the faces of `S` are onto and every
invariant covector of `S` is supported on a set `Us` of same-lift rows missing some row, then
`SingData.hS2Z` is contradicted. -/
theorem false_of_sing_sameLift_dual {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q) {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {S : Finset (Fin 5)} (honto : ∀ i ∈ S, S03Onto ν i)
    (Us : Finset (Fin 15)) (r₀ : Fin 15) (hr₀ : r₀ ∉ Us)
    (hsame : ∀ r ∈ Us, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r))
    (h : DualSuppInv S ν Us) : False :=
  false_of_sing_sameLift hP hα hN (fun i hi ↦ s03_surj_of_onto hG (honto i hi)) Us r₀ hr₀ hsame
    (s03_supp_of_dualSuppInv hG h)

/-! ### K2: invariant covectors on a line -/

/-- Every covector of every invariant set of the faces `S` is a multiple of `v`. -/
def DualLineInv (S : Finset (Fin 5)) (ν v : Fin 15 → K) : Prop :=
  ∀ W : Set (Fin 15 → K), S03DualInv S ν W → ∀ U ∈ W, ∃ t : K, U = t • v

theorem s03_sum_embedV4 (v : Fin 15 → K) (w : Vertex 4 → K) :
    ∑ u : Vertex 4, embedV4 v u * w u = ∑ r : Fin 15, v r * restrictV4 w r := by
  classical
  have himg : ∑ r : Fin 15, v r * restrictV4 w r =
      ∑ u ∈ Finset.univ.image v4Low, embedV4 v u * w u := by
    rw [Finset.sum_image fun a _ b _ h ↦ v4Low_injective h]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [embedV4_v4Low]; rfl
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
  by_cases ht : u = top4V
  · rw [ht, embedV4_top, zero_mul]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top u ht
    exact absurd (Finset.mem_image_of_mem v4Low (Finset.mem_univ r)) hu

/-- **K2, closure form for a line.** If every invariant covector is a multiple of `v`, the closure
contains `v^⊥`. -/
theorem s03_line_of_dualLineInv {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {ν v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h : DualLineInv S ν v) :
    ∀ w : Vertex 4 → K, w top4V = 0 → (∑ u : Vertex 4, embedV4 v u * w u = 0) →
      w ∈ kerImgClosure S Q b := by
  intro w hw hvw
  rw [s03_sum_embedV4] at hvw
  have := s03_mem_closure_of_dual hG (P := fun U ↦ ∃ t : K, U = t • v) h (restrictV4 w)
    fun U ⟨t, ht⟩ ↦ by
      subst ht
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hvw, mul_zero]
  rwa [embedV4_restrictV4 hw] at this

/-- **K2, closure form.** At a nondegenerate layered base point, for a set `S` of onto faces, the
closure cannot contain `v^⊥` for a covector `v` that is nonzero at every non-top slot. -/
theorem false_of_sing_line {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q) {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {S : Finset (Fin 5)}
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (v : Vertex 4 → K) (hvtop : v top4V = 0) (hv : ∀ u : Vertex 4, u ≠ top4V → v u ≠ 0)
    (hcl : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) : False :=
  (hP.1.1 x₀ x₁ x₂ x₃ hα hN S hSURJ).2 ⟨v, hvtop, hv, hcl⟩

/-- **K2, dual form.** For a face-independent gradient `ν`: if the faces of `S` are onto and every
invariant covector of `S` is a multiple of a covector `v` with no zero entry, then
`SingData.hS2Z` is contradicted. -/
theorem false_of_sing_line_dual {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q) {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {S : Finset (Fin 5)} (honto : ∀ i ∈ S, S03Onto ν i)
    (v : Fin 15 → K) (hv : ∀ r, v r ≠ 0) (h : DualLineInv S ν v) : False := by
  refine false_of_sing_line hP hα hN (fun i hi ↦ s03_surj_of_onto hG (honto i hi)) (embedV4 v)
    (embedV4_top v) (fun u hu ↦ ?_) (s03_line_of_dualLineInv hG h)
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top u hu
  rw [embedV4_v4Low]; exact hv r

/-! ### The same-lift rows -/

/-- The rows whose lifts through the faces of `S` agree: the largest `U_same(S)`. -/
def uSameRows (S : Finset (Fin 5)) : Finset (Fin 15) :=
  Finset.univ.filter fun r ↦ ∀ i ∈ S, ∀ j ∈ S,
    (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r)

theorem sameLift_of_mem_uSameRows {S : Finset (Fin 5)} :
    ∀ r ∈ uSameRows S, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r) :=
  fun _ hr ↦ (Finset.mem_filter.mp hr).2

private theorem uSame_iff_all :
    ∀ (S : Finset (Fin 5)) (r : Fin 15),
      (∀ i ∈ S, ∀ j ∈ S,
        (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r)) ↔
      ∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin 4, i.1 ≤ k.1 → k.1 < j.1 → v4Low r k = true := by
  decide

/-- **Lemma 3** (round `20261207-O1-sing02-close`): the lifts of slot `r` agree across `S` exactly
when `r` has entry `1` at every position `k` with `i ≤ k < j`, `i, j ∈ S`, i.e.
`U_same(S) = {u : u_k = 1 for min S ≤ k < max S}`. -/
theorem mem_uSameRows_iff {S : Finset (Fin 5)} {r : Fin 15} :
    r ∈ uSameRows S ↔
      ∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin 4, i.1 ≤ k.1 → k.1 < j.1 → v4Low r k = true := by
  rw [uSameRows, Finset.mem_filter, uSame_iff_all]
  simp

/-! ### The kill predicate -/

/-- **A kill of `SingData.hS2Z`**: the faces of `S` are onto at `ν`, and the closure is full (K1)
or contains every vector vanishing on a proper set of same-lift rows (K3). -/
def SingKill (S : Finset (Fin 5)) (ν : Fin 15 → K) : Prop :=
  (∀ i ∈ S, S03Onto ν i) ∧
    (S03NoInv S ν ∨ ∃ Us : Finset (Fin 15), (∃ r₀, r₀ ∉ Us) ∧
      (∀ r ∈ Us, ∀ i ∈ S, ∀ j ∈ S,
        (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r)) ∧
      DualSuppInv S ν Us)

/-- **A kill contradicts `SingData.hS2Z`** at a nondegenerate layered base point. -/
theorem false_of_singKill {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q) {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {S : Finset (Fin 5)} (h : SingKill S ν) : False := by
  rcases h with ⟨honto, hfull | ⟨Us, ⟨r₀, hr₀⟩, hsame, hsupp⟩⟩
  · exact false_of_s03_noInv hP hα hN hG honto hfull
  · exact false_of_sing_sameLift_dual hP hα hN hG honto Us r₀ hr₀ hsame hsupp

theorem singKill_of_noInv {S : Finset (Fin 5)} {ν : Fin 15 → K} (ho : ∀ i ∈ S, S03Onto ν i)
    (h : S03NoInv S ν) : SingKill S ν :=
  ⟨ho, Or.inl h⟩

theorem singKill_of_supp {S : Finset (Fin 5)} {ν : Fin 15 → K} {Us : Finset (Fin 15)}
    (ho : ∀ i ∈ S, S03Onto ν i) (hr₀ : (0 : Fin 15) ∉ Us)
    (hsame : ∀ r ∈ Us, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r))
    (h : DualSuppInv S ν Us) : SingKill S ν :=
  ⟨ho, Or.inr ⟨Us, ⟨0, hr₀⟩, hsame, h⟩⟩

/-! ### Scaling -/

theorem s03Scale_apply_eq_zero {t : K} (ht : t ≠ 0) {U : Fin 15 → K} {r : Fin 15}
    (h : s03Scale t U r = 0) : U r = 0 := by
  unfold s03Scale at h
  split_ifs at h
  · exact h
  · exact (mul_eq_zero.mp h).resolve_left ht

/-- `DualSuppInv` is invariant under scaling of the gradient. -/
theorem dualSuppInv_smul {S : Finset (Fin 5)} {ν : Fin 15 → K} {Us : Finset (Fin 15)} {t : K}
    (ht : t ≠ 0) (h : DualSuppInv S ν Us) : DualSuppInv S (t • ν) Us := by
  intro W hW U hU r hr
  have hinv : S03DualInv S ν (s03Scale t '' W) := by
    intro i hi j hj x hx V hV
    obtain ⟨U', hU', rfl⟩ := hV
    rw [← s03Pair_smul]
    refine hW i hi j hj x (fun U'' hU'' ↦ ?_) U' hU'
    rw [s03Pair_smul]
    exact hx _ ⟨U'', hU'', rfl⟩
  exact s03Scale_apply_eq_zero ht (h _ hinv _ ⟨U, hU, rfl⟩ r hr)

/-- `SingKill` is invariant under scaling of the gradient. -/
theorem singKill_smul {S : Finset (Fin 5)} {ν : Fin 15 → K} {t : K} (ht : t ≠ 0)
    (h : SingKill S ν) : SingKill S (t • ν) := by
  rcases h with ⟨honto, hfull | ⟨Us, hr₀, hsame, hsupp⟩⟩
  · exact ⟨fun i hi ↦ s03Onto_smul ht (honto i hi), Or.inl (s03NoInv_smul ht hfull)⟩
  · exact ⟨fun i hi ↦ s03Onto_smul ht (honto i hi),
      Or.inr ⟨Us, hr₀, hsame, dualSuppInv_smul ht hsupp⟩⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
