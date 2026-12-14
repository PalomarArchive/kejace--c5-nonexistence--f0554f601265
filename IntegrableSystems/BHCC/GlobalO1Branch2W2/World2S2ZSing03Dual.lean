/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertDispatch

/-!
# Sing cell `{0,3}`: dual closure certificates (`World2S2ZSing03Dual`)

A dual form of the `kerImgClosure` certificates, for a face-independent gradient `ν : Fin 15 → K`
(`G = fun _ ↦ ν` in `tauMat`). A covector `U : Fin 15 → K` pairs with the first-order map of the
upper face `i` through its column forms `s03Col U ν i col = ∑ r, U r * tauMat (fun _ ↦ ν) i r col`.

* `S03DualInv S ν W`: the set `W` of covectors is invariant: for `i, j ∈ S`, every `x` on which all
  `U ∈ W` vanish through face `j` is one on which all `U ∈ W` vanish through face `i`.
* `S03NoInv S ν`: every invariant set of covectors is `{0}` at most. This is "the closure of the
  faces of `S` is full" (`s03_full_of_noInv`).
* `S03Onto ν i`: no nonzero covector has all column forms zero; this is "face `i` is onto"
  (`s03_surj_of_onto`).
* `false_of_s03_noInv`: `S2ZClosureBlockedPerturbed Q` (the field `SingData.hS2Z`) forbids
  `S03NoInv S ν` for a set `S` of onto faces at a nondegenerate layered base point.
* `s03Col_eq_evalCol`: the column forms as explicit short expressions (`s03ColSpec`, by `decide`).
* `s03NoInv_smul`, `s03Onto_smul`: both properties are invariant under `ν ↦ t • ν`, `t ≠ 0`.

A certificate proves `∀ U ∈ W, P U = 0` for fifteen linear forms `P` (one ring identity per step,
linear in `U`), and then `U = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Column forms -/

/-- Entry code of `tauMat (fun _ ↦ ν) i r col`: `none` for `0`, `some none` for `1`,
`some (some s)` for `ν s`. -/
def s03EntryCode (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

theorem tauMat_const_eq_s03EntryCode (ν : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ ν) i r col =
      match s03EntryCode i r col with
      | none => 0
      | some none => 1
      | some (some s) => ν s := by
  unfold tauMat s03EntryCode
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

/-- The nonzero entries of column `col` of face `i`, over the rows `rs`. -/
def s03ColSpecAux (i : Fin 5) (col : Fin 26) : List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match s03EntryCode i r col with
    | none => s03ColSpecAux i col rs
    | some code => (r, code) :: s03ColSpecAux i col rs

/-- The nonzero entries of column `col` of face `i`. -/
def s03ColSpec (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  s03ColSpecAux i col (List.finRange 15)

/-- Evaluation of a column specification on a covector `U` and a gradient `ν`. -/
def s03EvalCol (U ν : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + s03EvalCol U ν ts
  | (r, some s) :: ts => U r * ν s + s03EvalCol U ν ts

/-- The column form of the covector `U` on column `col` of face `i`. -/
def s03Col (U ν : Fin 15 → K) (i : Fin 5) (col : Fin 26) : K :=
  ∑ r : Fin 15, U r * tauMat (fun _ ↦ ν) i r col

private theorem list_sum_col_eq_s03EvalCol (U ν : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ ν) i r col).sum =
        s03EvalCol U ν (s03ColSpecAux i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, s03ColSpecAux,
      list_sum_col_eq_s03EvalCol U ν i col rs]
    rw [tauMat_const_eq_s03EntryCode]
    cases s03EntryCode i r col with
    | none => simp
    | some code =>
      cases code with
      | none => simp [s03EvalCol]
      | some s => simp [s03EvalCol]

/-- The column form as the evaluation of its specification. -/
theorem s03Col_eq_evalCol (U ν : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : s03ColSpec i col = spec) :
    s03Col U ν i col = s03EvalCol U ν spec := by
  rw [s03Col, ← hspec, s03ColSpec, ← list_sum_col_eq_s03EvalCol U ν i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

/-- The pairing of the covector `U` with the image of `x` under face `i`. -/
def s03Pair (U ν : Fin 15 → K) (i : Fin 5) (x : Fin 26 → K) : K :=
  ∑ col : Fin 26, s03Col U ν i col * x col

theorem s03Pair_eq_dot (U ν : Fin 15 → K) (i : Fin 5) (x : Fin 26 → K) :
    s03Pair U ν i x = ∑ r : Fin 15, U r * (tauMat (fun _ ↦ ν) i *ᵥ x) r := by
  simp only [s03Pair, s03Col, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

theorem s03Pair_add (U ν : Fin 15 → K) (i : Fin 5) (x y : Fin 26 → K) :
    s03Pair U ν i (x + y) = s03Pair U ν i x + s03Pair U ν i y := by
  simp only [s03Pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem s03Pair_smul_single (U ν : Fin 15 → K) (i : Fin 5) (col : Fin 26) (t : K) :
    s03Pair U ν i (t • Pi.single col 1) = t * s03Col U ν i col := by
  rw [s03Pair, Finset.sum_eq_single col]
  · simp; ring
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The pairing with a sparse vector. -/
theorem s03Pair_sparseVec (U ν : Fin 15 → K) (i : Fin 5) (l : List (Fin 26 × K)) :
    s03Pair U ν i (sparseVec l) = (l.map fun p ↦ p.2 * s03Col U ν i p.1).sum := by
  induction l with
  | nil => simp [sparseVec_nil, s03Pair]
  | cons p rest ih =>
    rw [sparseVec_cons, s03Pair_add, s03Pair_smul_single, ih, List.map_cons, List.sum_cons]

/-! ### Invariant sets of covectors -/

/-- The set `W` of covectors is invariant under the faces of `S`. -/
def S03DualInv (S : Finset (Fin 5)) (ν : Fin 15 → K) (W : Set (Fin 15 → K)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x : Fin 26 → K,
    (∀ U ∈ W, s03Pair U ν j x = 0) → ∀ U ∈ W, s03Pair U ν i x = 0

/-- No nonzero covector lies in an invariant set: the closure of the faces of `S` is full. -/
def S03NoInv (S : Finset (Fin 5)) (ν : Fin 15 → K) : Prop :=
  ∀ W : Set (Fin 15 → K), S03DualInv S ν W → ∀ U ∈ W, U = 0

/-- No nonzero covector has all column forms on face `i` zero: face `i` is onto. -/
def S03Onto (ν : Fin 15 → K) (i : Fin 5) : Prop :=
  ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν i col = 0) → U = 0

/-- A vector outside a subspace of `K¹⁵` is separated from it by a covector. -/
theorem s03_exists_covector {E : Submodule K (Fin 15 → K)} {y : Fin 15 → K} (hy : y ∉ E) :
    ∃ U : Fin 15 → K, (∀ w ∈ E, ∑ r : Fin 15, U r * w r = 0) ∧ ∑ r : Fin 15, U r * y r ≠ 0 := by
  classical
  obtain ⟨f, hfy, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have hrep (w : Fin 15 → K) :
      f w = ∑ r : Fin 15, f (fun j ↦ if r = j then 1 else 0) * w r := by
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_eq_mul, mul_comm]
  refine ⟨fun r ↦ f (fun j ↦ if r = j then 1 else 0), fun w hw ↦ ?_, ?_⟩
  · rw [← hrep]
    have : f w ∈ E.map f := Submodule.mem_map_of_mem hw
    rw [hf] at this
    exact (Submodule.mem_bot K).mp this
  · rw [← hrep]; exact hfy

theorem s03_tauUp_embedV5 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (x : Fin 26 → K) (i : Fin 5) :
    tauUp Q b (embedV5 x) i = embedV4 (tauMat (fun _ ↦ ν) i *ᵥ x) := by
  conv_rhs => rw [← restrictV5_embedV5 x, ← hG, embedV4_restrictV4 (tauUp_top Q b _ i)]

/-- **Full closure from a dual certificate.** -/
theorem s03_full_of_noInv {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h : S03NoInv S ν) :
    ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure S Q b := by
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
  have hmemE (y : Fin 15 → K) (hy : ∀ U ∈ W, ∑ r : Fin 15, U r * y r = 0) : y ∈ E15 := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    exact hUy (hy U hU)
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
  have hzero := h W hinv
  intro w hw
  have h15 : restrictV4 w ∈ E15 :=
    hmemE _ fun U hU ↦ by rw [hzero U hU]; simp
  have := (hE15 _).mp h15
  rwa [embedV4_restrictV4 hw] at this

/-- **Surjectivity of a face from a dual certificate.** -/
theorem s03_surj_of_onto {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} (h : S03Onto ν i) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
  classical
  intro w
  let R : Submodule K (Fin 15 → K) := LinearMap.range (Matrix.mulVecLin (tauMat (fun _ ↦ ν) i))
  have hmem : restrictV4 w ∈ R := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    have hU0 : U = 0 := h U fun col ↦ by
      have hc : tauMat (fun _ ↦ ν) i *ᵥ Pi.single col 1 ∈ R := ⟨Pi.single col 1, rfl⟩
      have := hU _ hc
      rw [← s03Pair_eq_dot] at this
      have h1 := s03Pair_smul_single U ν i col 1
      rw [one_smul, one_mul] at h1
      rw [← h1]; exact this
    exact hUy (by rw [hU0]; simp)
  obtain ⟨x, hx⟩ := hmem
  refine ⟨embedV5 x, fun v hv ↦ ?_⟩
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
  have h1 := congrFun (hG (embedV5 x) i) r
  rw [restrictV5_embedV5] at h1
  have h2 : (tauMat (fun _ ↦ ν) i *ᵥ x) r = restrictV4 w r := congrFun hx r
  exact h1.trans h2

/-- **The kill.** `S2ZClosureBlockedPerturbed Q` forbids a dual certificate on a set of onto faces
at a nondegenerate layered base point. -/
theorem false_of_s03_noInv {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {S : Finset (Fin 5)} (honto : ∀ i ∈ S, S03Onto ν i) (hfull : S03NoInv S ν) : False :=
  (hP.1.1 x₀ x₁ x₂ x₃ hα hN S fun i hi ↦ s03_surj_of_onto hG (honto i hi)).1
    (s03_full_of_noInv hG hfull)

/-! ### Scaling -/

/-- The covector `U` with its four `W₃` entries multiplied by `t`. -/
def s03Scale (t : K) (U : Fin 15 → K) : Fin 15 → K :=
  fun r ↦ if r.1 < 11 then U r else t * U r

theorem tauMat_const_smul (t : K) (ν : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ t • ν) i r col =
      (if r.1 < 11 then 1 else t) * tauMat (fun _ ↦ ν) i r col := by
  rw [tauMat_const_eq_s03EntryCode, tauMat_const_eq_s03EntryCode]
  unfold s03EntryCode
  split_ifs with hr hc
  · simp
  · simp
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> simp

theorem s03Col_smul (t : K) (U ν : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    s03Col U (t • ν) i col = s03Col (s03Scale t U) ν i col := by
  unfold s03Col s03Scale
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tauMat_const_smul]
  split_ifs <;> ring

theorem s03Pair_smul (t : K) (U ν : Fin 15 → K) (i : Fin 5) (x : Fin 26 → K) :
    s03Pair U (t • ν) i x = s03Pair (s03Scale t U) ν i x := by
  unfold s03Pair
  exact Finset.sum_congr rfl fun col _ ↦ by rw [s03Col_smul]

theorem s03Scale_eq_zero {t : K} (ht : t ≠ 0) {U : Fin 15 → K} (h : s03Scale t U = 0) :
    U = 0 := by
  funext r
  have hr := congrFun h r
  unfold s03Scale at hr
  split_ifs at hr
  · exact hr
  · exact (mul_eq_zero.mp hr).resolve_left ht

/-- `S03NoInv` is invariant under scaling of the gradient. -/
theorem s03NoInv_smul {S : Finset (Fin 5)} {ν : Fin 15 → K} {t : K} (ht : t ≠ 0)
    (h : S03NoInv S ν) : S03NoInv S (t • ν) := by
  intro W hW U hU
  have hinv : S03DualInv S ν (s03Scale t '' W) := by
    intro i hi j hj x hx V hV
    obtain ⟨U', hU', rfl⟩ := hV
    rw [← s03Pair_smul]
    refine hW i hi j hj x (fun U'' hU'' ↦ ?_) U' hU'
    rw [s03Pair_smul]
    exact hx _ ⟨U'', hU'', rfl⟩
  exact s03Scale_eq_zero ht (h _ hinv _ ⟨U, hU, rfl⟩)

/-- `S03Onto` is invariant under scaling of the gradient. -/
theorem s03Onto_smul {ν : Fin 15 → K} {i : Fin 5} {t : K} (ht : t ≠ 0)
    (h : S03Onto ν i) : S03Onto (t • ν) i := by
  intro U hU
  exact s03Scale_eq_zero ht (h _ fun col ↦ by rw [← s03Col_smul]; exact hU col)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
