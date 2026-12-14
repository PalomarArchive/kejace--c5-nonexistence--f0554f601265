module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# The ten-coordinate two-lag projection

Coordinates `0,…,5` are the missing local pairs `01,02,03,12,13,23`.
They correspond to occupied pairs `23,13,12,03,02,01` in `w2V`.
Coordinates `6,…,9` are the four lag covectors. Input coordinates are
missing global pairs `01,02,03,04,12,13,14,23,24,34`.
-/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.TwoLagProjection

variable {K : Type*} [Field K]

/-- The ten increasing missing pairs, in lexicographic order. -/
def missingPair : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

/-- The six increasing local missing pairs. -/
def localPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

/-- Local pair index; the fallback is irrelevant for increasing pairs. -/
def localIndex (p q : Fin 4) : Fin 6 :=
  if p = 0 then (if q = 1 then 0 else if q = 2 then 1 else 2)
  else if p = 1 then (if q = 2 then 3 else 4) else 5

/-- Delete a face index. Its value at the deleted index is unused. -/
def faceIndex (i j : Fin 5) : Fin 4 :=
  ⟨if j < i then j.val else j.val - 1, by split_ifs <;> omega⟩

/-- The lower lag at the left end of a missing pair. -/
def leftLag (c : Fin 10) : Fin 4 :=
  ⟨(missingPair c).1.val, by fin_cases c <;> decide⟩

/-- The lower lag at the right end of a missing pair. -/
def rightLag (c : Fin 10) : Fin 4 :=
  ⟨(missingPair c).2.val - 1, by fin_cases c <;> decide⟩

/-- Embed the local lag index after the six weight-two entries. -/
def lagSlot (p : Fin 4) : Fin 10 := ⟨6 + p.val, by omega⟩

/-- Formula (13), including both lag terms on direct columns. -/
def dual (g : Fin 4 → K) (i : Fin 5) (U : Fin 10 → K) (c : Fin 10) : K :=
  let m := (missingPair c).1
  let n := (missingPair c).2
  (if i ≠ m ∧ i ≠ n then
    U ((localIndex (faceIndex i m) (faceIndex i n)).castAdd 4) else 0) +
  (if i ≠ m then g (rightLag c) * U (lagSlot (faceIndex i m)) else 0) +
  (if i ≠ n then g (leftLag c) * U (lagSlot (faceIndex i n)) else 0)

/-- The exact ten by ten dual linear map. -/
def dualMap (g : Fin 4 → K) (i : Fin 5) : (Fin 10 → K) →ₗ[K] (Fin 10 → K) where
  toFun := dual g i
  map_add' U V := by
    funext c
    simp only [dual, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a U := by
    funext c
    simp only [dual, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The two neighbors needed for an invertible anchor; boundary conditions are omitted. -/
def Anchor (g : Fin 4 → K) (h : Fin 5) : Prop :=
  (∀ p : Fin 4, p.val + 1 = h.val → g p ≠ 0) ∧
  (∀ p : Fin 4, p.val = h.val → g p ≠ 0)

/-- The three possible triple columns for a two-element lag support. -/
def edges (T : Finset (Fin 4)) : Finset (Fin 10) :=
  Finset.univ.filter fun c ↦ leftLag c ∈ T ∧ rightLag c ∈ T

/-- Covectors supported on a given collection of missing pairs. -/
def Supported (T : Finset (Fin 4)) (v : Fin 10 → K) : Prop :=
  ∀ c, c ∉ edges T → v c = 0

/-- Equality of all five pullback images of a projected covector space. -/
def CommonImage (g : Fin 4 → K) (H : Submodule K (Fin 10 → K)) (h : Fin 5) : Prop :=
  ∀ i, H.map (dualMap g i) = H.map (dualMap g h)

/-- The coordinate formula, usable without unfolding the linear map. -/
theorem dualMap_apply (g : Fin 4 → K) (i : Fin 5) (U : Fin 10 → K) (c : Fin 10) :
    dualMap g i U c = dual g i U c := rfl


/-- Every global missing pair has increasing endpoints. -/
theorem missingPair_increasing (c : Fin 10) : (missingPair c).1 < (missingPair c).2 := by
  fin_cases c <;> decide

/-- The ten columns exhaust the increasing global missing pairs. -/
theorem missingPair_complete : ∀ m n : Fin 5, m < n → ∃ c, missingPair c = (m,n) := by
  decide

/-- The local weight-two order is exactly increasing missing-pair order. -/
theorem localIndex_localPair : ∀ r : Fin 6,
    localIndex (localPair r).1 (localPair r).2 = r := by decide

/-- Private columns recover the four lag entries before any direct entries. -/
theorem dual_anchor_kernel (g : Fin 4 → K) (h : Fin 5) (ha : Anchor g h)
    (U : Fin 10 → K) (hz : dualMap g h U = 0) : U = 0 := by
  have hc (c : Fin 10) : dual g h U c = 0 := congrFun hz c
  fin_cases h
  · have hq : g 0 ≠ 0 := ha.2 0 (by decide)
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    have h4 := hc 4
    have h5 := hc 5
    have h6 := hc 6
    have h7 := hc 7
    have h8 := hc 8
    have h9 := hc 9
    simp [dual, missingPair, localIndex, faceIndex, leftLag, rightLag, lagSlot]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have l0 : U 6 = 0 := h0.resolve_left hq
    have l1 : U 7 = 0 := h1.resolve_left hq
    have l2 : U 8 = 0 := h2.resolve_left hq
    have l3 : U 9 = 0 := h3.resolve_left hq
    funext r
    simp only [l0, l1, l2, l3, mul_zero, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    fin_cases r <;> assumption
  · have hp : g 0 ≠ 0 := ha.1 0 (by decide)
    have hq : g 1 ≠ 0 := ha.2 1 (by decide)
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    have h4 := hc 4
    have h5 := hc 5
    have h6 := hc 6
    have h7 := hc 7
    have h8 := hc 8
    have h9 := hc 9
    simp [dual, missingPair, localIndex, faceIndex, leftLag, rightLag, lagSlot]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have l0 : U 6 = 0 := h0.resolve_left hp
    have l1 : U 7 = 0 := h4.resolve_left hq
    have l2 : U 8 = 0 := h5.resolve_left hq
    have l3 : U 9 = 0 := h6.resolve_left hq
    funext r
    simp only [l0, l1, l2, l3, mul_zero, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    fin_cases r <;> assumption
  · have hp : g 1 ≠ 0 := ha.1 1 (by decide)
    have hq : g 2 ≠ 0 := ha.2 2 (by decide)
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    have h4 := hc 4
    have h5 := hc 5
    have h6 := hc 6
    have h7 := hc 7
    have h8 := hc 8
    have h9 := hc 9
    simp [dual, missingPair, localIndex, faceIndex, leftLag, rightLag, lagSlot]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have l0 : U 6 = 0 := h1.resolve_left hp
    have l1 : U 7 = 0 := h4.resolve_left hp
    have l2 : U 8 = 0 := h7.resolve_left hq
    have l3 : U 9 = 0 := h8.resolve_left hq
    funext r
    simp only [l0, l1, l2, l3, mul_zero, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    fin_cases r <;> assumption
  · have hp : g 2 ≠ 0 := ha.1 2 (by decide)
    have hq : g 3 ≠ 0 := ha.2 3 (by decide)
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    have h4 := hc 4
    have h5 := hc 5
    have h6 := hc 6
    have h7 := hc 7
    have h8 := hc 8
    have h9 := hc 9
    simp [dual, missingPair, localIndex, faceIndex, leftLag, rightLag, lagSlot]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have l0 : U 6 = 0 := h2.resolve_left hp
    have l1 : U 7 = 0 := h5.resolve_left hp
    have l2 : U 8 = 0 := h7.resolve_left hp
    have l3 : U 9 = 0 := h9.resolve_left hq
    funext r
    simp only [l0, l1, l2, l3, mul_zero, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    fin_cases r <;> assumption
  · have hp : g 3 ≠ 0 := ha.1 3 (by decide)
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    have h4 := hc 4
    have h5 := hc 5
    have h6 := hc 6
    have h7 := hc 7
    have h8 := hc 8
    have h9 := hc 9
    simp [dual, missingPair, localIndex, faceIndex, leftLag, rightLag, lagSlot]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have l0 : U 6 = 0 := h3.resolve_left hp
    have l1 : U 7 = 0 := h6.resolve_left hp
    have l2 : U 8 = 0 := h8.resolve_left hp
    have l3 : U 9 = 0 := h9.resolve_left hp
    funext r
    simp only [l0, l1, l2, l3, mul_zero, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    fin_cases r <;> assumption

/-- An anchor loses no projected covectors. -/
theorem dual_anchor_injective (g : Fin 4 → K) (h : Fin 5) (ha : Anchor g h) :
    Function.Injective (dualMap g h) := by
  intro U V huv
  apply sub_eq_zero.mp
  apply dual_anchor_kernel g h ha
  rw [map_sub, huv, sub_self]

/-- In equal dimension the private-pivot injection is also a surjection. -/
theorem dual_anchor_surjective (g : Fin 4 → K) (h : Fin 5) (ha : Anchor g h) :
    Function.Surjective (dualMap g h) :=
  LinearMap.surjective_of_injective (dual_anchor_injective g h ha)

/-- The left endpoint face has just one lag contribution. -/
theorem dual_left_face (g : Fin 4 → K) (U : Fin 10 → K) (c : Fin 10) :
    dual g (missingPair c).1 U c =
      g (leftLag c) * U (lagSlot (faceIndex (missingPair c).1 (missingPair c).2)) := by
  fin_cases c <;> simp [dual, missingPair]

/-- The right endpoint face has just one lag contribution. -/
theorem dual_right_face (g : Fin 4 → K) (U : Fin 10 → K) (c : Fin 10) :
    dual g (missingPair c).2 U c =
      g (rightLag c) * U (lagSlot (faceIndex (missingPair c).2 (missingPair c).1)) := by
  fin_cases c <;> simp [dual, missingPair]

/-- Equality of images supplies an actual transfer of each covector. -/
theorem exists_transfer {g : Fin 4 → K} {H : Submodule K (Fin 10 → K)} {h : Fin 5}
    (hc : CommonImage g H h) {U : Fin 10 → K} (hU : U ∈ H) (i : Fin 5) :
    ∃ V ∈ H, dualMap g i V = dualMap g h U := by
  have hm := Submodule.mem_map_of_mem (f := dualMap g h) hU
  rw [← hc i] at hm
  exact hm

/-- Formula (13) at the two endpoint faces confines the common image to `E(T)`. -/
theorem commonImage_supported {g : Fin 4 → K} {T : Finset (Fin 4)}
    (hg : ∀ p, p ∉ T → g p = 0) {H : Submodule K (Fin 10 → K)} {h : Fin 5}
    (hc : CommonImage g H h) {U : Fin 10 → K} (hU : U ∈ H) :
    Supported T (dualMap g h U) := by
  intro c hn
  have hn' : ¬ (leftLag c ∈ T ∧ rightLag c ∈ T) := by
    simpa only [edges, Finset.mem_filter, Finset.mem_univ, true_and] using hn
  by_cases hl : leftLag c ∈ T
  · have hr : rightLag c ∉ T := fun hr ↦ hn' ⟨hl, hr⟩
    obtain ⟨V, _, hv⟩ := exists_transfer hc hU (missingPair c).2
    rw [← hv, dualMap_apply, dual_right_face, hg _ hr, zero_mul]
  · obtain ⟨V, _, hv⟩ := exists_transfer hc hU (missingPair c).1
    rw [← hv, dualMap_apply, dual_left_face, hg _ hl, zero_mul]

/-- Every face image equals the supported anchor image. -/
theorem commonImage_supported_all {g : Fin 4 → K} {T : Finset (Fin 4)}
    (hg : ∀ p, p ∉ T → g p = 0) {H : Submodule K (Fin 10 → K)} {h : Fin 5}
    (hc : CommonImage g H h) (i : Fin 5) {U : Fin 10 → K} (hU : U ∈ H) :
    Supported T (dualMap g i U) := by
  have hm := Submodule.mem_map_of_mem (f := dualMap g i) hU
  rw [hc i] at hm
  obtain ⟨V, hV, hv⟩ := hm
  rw [← hv]
  exact commonImage_supported hg hc hV

/-- The edge support has three coordinates for every two-element lag support. -/
theorem edges_card_two (T : Finset (Fin 4)) (hT : T.card = 2) : (edges T).card = 3 := by
  revert hT
  decide +revert

/-- Image equality transfers the anchor injection to the restriction on `H`. -/
theorem commonImage_injOn {g : Fin 4 → K} {H : Submodule K (Fin 10 → K)} {h : Fin 5}
    (ha : Anchor g h) (hc : CommonImage g H h) (i : Fin 5) :
    Set.InjOn (dualMap g i) H := by
  let e := LinearEquiv.ofBijective (dualMap g h)
    ⟨dual_anchor_injective g h ha, dual_anchor_surjective g h ha⟩
  apply LinearMap.disjoint_ker_iff_injOn.mp
  apply Submodule.disjoint_ker_of_finrank_le
  rw [hc i]
  exact (e.finrank_map_eq H).symm.le

/-- Projecting a commuting family preserves equality of pullback images. -/
theorem projected_commonImage
    (g : Fin 4 → K) (J : Fin 5 → (Fin 15 → K) →ₗ[K] (Fin 26 → K))
    (π : (Fin 15 → K) →ₗ[K] (Fin 10 → K))
    (q : (Fin 26 → K) →ₗ[K] (Fin 10 → K))
    (comm : ∀ i, q.comp (J i) = (dualMap g i).comp π)
    (W : Submodule K (Fin 15 → K)) (h : Fin 5)
    (hc : ∀ i, W.map (J i) = W.map (J h)) : CommonImage g (W.map π) h := by
  intro i
  calc
    (W.map π).map (dualMap g i) = (W.map (J i)).map q := by
      rw [← Submodule.map_comp, ← Submodule.map_comp, comm i]
    _ = (W.map (J h)).map q := by rw [hc i]
    _ = (W.map π).map (dualMap g h) := by
      rw [← Submodule.map_comp, ← Submodule.map_comp, comm h]

/-- No lost dimensions, in a form separating the algebra from the finite Jacobian tables.
`low i c` records the direct bottom/singleton columns on face `i`. -/
theorem no_lost_dimensions
    (g : Fin 4 → K) (h : Fin 5) (ha : Anchor g h)
    (J : Fin 5 → (Fin 15 → K) →ₗ[K] (Fin 26 → K))
    (π : (Fin 15 → K) →ₗ[K] (Fin 10 → K))
    (q : (Fin 26 → K) →ₗ[K] (Fin 10 → K))
    (comm : ∀ i, q.comp (J i) = (dualMap g i).comp π)
    (hJ : Function.Injective (J h)) (low : Fin 5 → Fin 26 → Prop)
    (hempty : ∀ c, ∃ i, ¬ low i c)
    (hlow : ∀ i U, π U = 0 → ∀ c, ¬ low i c → J i U c = 0)
    (W : Submodule K (Fin 15 → K))
    (hc : ∀ i, W.map (J i) = W.map (J h)) : Set.InjOn π W := by
  have hproj := projected_commonImage g J π q comm W h hc
  have hk : ∀ U ∈ W, π U = 0 → U = 0 := by
    intro U hU hp
    have hz : J h U = 0 := by
      funext c
      obtain ⟨i, hi⟩ := hempty c
      have hm := Submodule.mem_map_of_mem (f := J h) hU
      rw [← hc i] at hm
      obtain ⟨V, hV, hv⟩ := hm
      have hvp : π V = 0 := by
        apply commonImage_injOn ha hproj i (Submodule.mem_map_of_mem hV)
          (W.map π).zero_mem
        change (dualMap g i) (π V) = (dualMap g i) 0
        rw [map_zero, ← LinearMap.comp_apply, ← comm i, LinearMap.comp_apply, hv,
          ← LinearMap.comp_apply, comm h, LinearMap.comp_apply, hp, map_zero]
      rw [← hv]
      exact hlow i V hvp c hi
    exact hJ (by simpa using hz)
  intro U hU V hV huv
  exact sub_eq_zero.mp (hk _ (W.sub_mem hU hV) (by rw [map_sub, huv, sub_self]))

/-- In particular the full covector space has no larger dimension than its projection. -/
theorem finrank_le_projection
    (π : (Fin 15 → K) →ₗ[K] (Fin 10 → K)) (W : Submodule K (Fin 15 → K))
    (hi : Set.InjOn π W) : Module.finrank K W ≤ Module.finrank K (W.map π) := by
  apply LinearMap.finrank_le_finrank_of_injective
    (f := (π.domRestrict W).codRestrict (W.map π) fun U ↦
      Submodule.mem_map_of_mem U.property)
  intro U V hUV
  exact Subtype.ext (hi U.property V.property (congrArg Subtype.val hUV))

/-- Every face pullback is confined to the edge support. -/
def Admissible (g : Fin 4 → K) (T : Finset (Fin 4)) (U : Fin 10 → K) : Prop :=
  ∀ i, Supported T (dualMap g i U)

/-- On the nonconsecutive supports the lag coordinate `L₀` detects every covector. -/
theorem nonconsec_kernel (a b : K) (ha : a ≠ 0) (k : Fin 4)
    (hk : k = 2 ∨ k = 3) (U : Fin 10 → K)
    (hs : Admissible (fun p ↦ if p = 0 then a else if p = k then b else 0) {0,k} U)
    (h6 : U 6 = 0) : U = 0 := by
  rcases hk with rfl | rfl
  · have s0 := hs 0 1 (by decide)
    have s1 := hs 0 3 (by decide)
    have s2 := hs 0 4 (by decide)
    have s3 := hs 0 5 (by decide)
    have s4 := hs 0 6 (by decide)
    have s5 := hs 0 8 (by decide)
    have s6 := hs 0 9 (by decide)
    have s7 := hs 3 4 (by decide)
    have s8 := hs 3 1 (by decide)
    simp [dualMap_apply, dual, missingPair, localIndex, faceIndex, leftLag, rightLag,
      lagSlot, ha, h6] at s0 s1 s2 s3 s4 s5 s6 s7 s8
    funext r
    fin_cases r <;> simp_all
  · have s0 := hs 0 1 (by decide)
    have s1 := hs 0 2 (by decide)
    have s2 := hs 0 4 (by decide)
    have s3 := hs 0 5 (by decide)
    have s4 := hs 0 6 (by decide)
    have s5 := hs 0 7 (by decide)
    have s6 := hs 0 8 (by decide)
    have s7 := hs 4 7 (by decide)
    have s8 := hs 4 2 (by decide)
    simp [dualMap_apply, dual, missingPair, localIndex, faceIndex, leftLag, rightLag,
      lagSlot, ha, h6] at s0 s1 s2 s3 s4 s5 s6 s7 s8
    funext r
    fin_cases r <;> simp_all

/-- The nonconsecutive projected space has dimension at most one. -/
theorem nonconsec_finrank (a b : K) (ha : a ≠ 0) (k : Fin 4)
    (hk : k = 2 ∨ k = 3) (H : Submodule K (Fin 10 → K))
    (hs : ∀ U ∈ H,
      Admissible (fun p ↦ if p = 0 then a else if p = k then b else 0) {0,k} U) :
    Module.finrank K H ≤ 1 := by
  let f : H →ₗ[K] K := (LinearMap.proj 6).comp H.subtype
  have hi : Function.Injective f := by
    intro U V he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply nonconsec_kernel a b ha k hk _ (hs _ (H.sub_mem U.property V.property))
    exact sub_eq_zero.mpr he
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- The anchor of a consecutive support allows exactly its three triangle output entries. -/
theorem consec_output_support (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (j : Fin 2) (U : Fin 10 → K)
    (hs : Admissible (fun p ↦ if p.val = j.val then a
      else if p.val = j.val + 1 then b else 0)
      {⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} U) :
    ∀ r : Fin 10, r.val ≠ (if j = 0 then 0 else 3) →
      r.val ≠ 6 + j.val → r.val ≠ 7 + j.val → U r = 0 := by
  fin_cases j
  · have s0 := hs 1 2 (by decide)
    have s1 := hs 1 3 (by decide)
    have s2 := hs 1 5 (by decide)
    have s3 := hs 1 6 (by decide)
    have s4 := hs 1 7 (by decide)
    have s5 := hs 1 8 (by decide)
    have s6 := hs 1 9 (by decide)
    simp [dualMap_apply, dual, missingPair, localIndex, faceIndex, leftLag, rightLag,
      lagSlot, hb] at s0 s1 s2 s3 s4 s5 s6
    intro r
    fin_cases r <;> simp_all
  · have s0 := hs 2 0 (by decide)
    have s1 := hs 2 1 (by decide)
    have s2 := hs 2 2 (by decide)
    have s3 := hs 2 3 (by decide)
    have s4 := hs 2 6 (by decide)
    have s5 := hs 2 8 (by decide)
    have s6 := hs 2 9 (by decide)
    simp [dualMap_apply, dual, missingPair, localIndex, faceIndex, leftLag, rightLag,
      lagSlot, ha, hb] at s0 s1 s2 s3 s4 s5 s6
    intro r
    fin_cases r <;> simp_all

/-- Linear forms in the three triangle output variables. -/
def linearValue (α β γ w v l : K) : K := α*w + β*v + γ*l

/-- Quadratic multiaffine forms in the three triangle output variables. -/
def quadraticValue (α β γ w v l : K) : K := α*w*v + β*w*l + γ*v*l

/-- The three proportional linear pullbacks have the same unique coefficient line. -/
theorem linear_pullbacks_line (a b α β γ e₀ e₂ : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₀ : ∀ x y z, linearValue α β γ z (a*x+b*z) (a*y+b*z) =
      e₀ * linearValue α β γ y (a*x+b*y) (a*y+b*z))
    (h₂ : ∀ x y z, linearValue α β γ x (a*x+b*y) (a*x+b*z) =
      e₂ * linearValue α β γ y (a*x+b*y) (a*y+b*z)) :
    α + b*β = 0 ∧ α + a*γ = 0 := by
  have x₀ := h₀ 1 0 0
  have y₀ := h₀ 0 1 0
  have z₀ := h₀ 0 0 1
  have x₂ := h₂ 1 0 0
  have y₂ := h₂ 0 1 0
  have z₂ := h₂ 0 0 1
  simp [linearValue] at x₀ y₀ z₀ x₂ y₂ z₂
  by_cases hβ : β = 0
  · simp only [hβ, zero_mul, add_zero] at x₂ y₀
    have hαγ : α + a*γ = 0 := by linear_combination x₂
    have hγ : γ = 0 := by
      apply (mul_eq_zero.mp (show a*γ = 0 by linear_combination y₀ + e₀*hαγ)).resolve_left ha
    simpa [hβ, hγ] using And.intro hαγ hαγ
  by_cases hγ : γ = 0
  · simp only [hγ, zero_mul, add_zero] at z₀ y₂
    have hαβ : α + b*β = 0 := by linear_combination z₀
    have hβ' : β = 0 := by
      apply (mul_eq_zero.mp (show b*β = 0 by linear_combination y₂ + e₂*hαβ)).resolve_left hb
    simpa [hβ', hγ] using And.intro hαβ hαβ
  have he₀ : e₀ = 1 := by
    apply (mul_eq_zero.mp (show (e₀-1)*(a*β) = 0 by linear_combination -x₀)).resolve_right
      (mul_ne_zero ha hβ) |> sub_eq_zero.mp
  have he₂ : e₂ = 1 := by
    apply (mul_eq_zero.mp (show (e₂-1)*(b*γ) = 0 by linear_combination -z₂)).resolve_right
      (mul_ne_zero hb hγ) |> sub_eq_zero.mp
  rw [he₀, one_mul] at y₀
  rw [he₂, one_mul] at y₂
  constructor
  · linear_combination -y₀
  · linear_combination -y₂

/-- A quadratic multiaffine form with the three proportional pullbacks is zero.
This includes `a = b` and `a + b = 0`. -/
theorem quadratic_pullbacks_zero (a b α β γ e₀ e₂ : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (he₀ : e₀ ≠ 0)
    (h₀ : ∀ x y z, quadraticValue α β γ z (a*x+b*z) (a*y+b*z) =
      e₀ * quadraticValue α β γ y (a*x+b*y) (a*y+b*z))
    (h₂ : ∀ x y z, quadraticValue α β γ x (a*x+b*y) (a*x+b*z) =
      e₂ * quadraticValue α β γ y (a*x+b*y) (a*y+b*z)) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have z₀ := h₀ 0 0 1
  have y₀ := h₀ 0 1 0
  have x₂ := h₂ 1 0 0
  simp [quadraticValue] at z₀ y₀ x₂
  have sb : α + β + b*γ = 0 :=
    (mul_eq_zero.mp (show b*(α+β+b*γ) = 0 by linear_combination z₀)).resolve_left hb
  have sa : α + β + a*γ = 0 :=
    (mul_eq_zero.mp (show a*(α+β+a*γ) = 0 by linear_combination x₂)).resolve_left ha
  have sm : b*α + a*β + a*b*γ = 0 :=
    by linear_combination (y₀.resolve_left he₀)
  by_cases hab : a = b
  · subst b
    let A := -a*α
    let B := -a*β
    let D := a^2*γ
    have sd : D = A+B := by dsimp [A, B, D]; linear_combination a*sa
    have u := h₀ 1 1 0
    have v := h₀ 0 1 1
    have w := h₂ 1 1 0
    have r := h₂ 1 0 1
    have t := h₂ 0 1 1
    simp [quadraticValue] at u v w r t
    have su : D = e₀*B := by
      dsimp [D, B]; linear_combination u + (2*a*e₀)*sa
    have sv : A = e₀*A := by
      dsimp [A]; linear_combination v - (2*a*(1-e₀))*sa
    have sw : B = e₂*B := by
      dsimp [B]; linear_combination w - (2*a*(1-e₂))*sa
    have sr : A = e₂*D := by
      dsimp [A, D]; linear_combination r - (2*a)*sa
    have st : D = e₂*A := by
      dsimp [A, D]; linear_combination t + (2*a*e₂)*sa
    have hz : A = 0 ∧ B = 0 ∧ D = 0 := by
      by_cases hA : A = 0
      · have hD : D = 0 := by simpa [hA] using st
        exact ⟨hA, by linear_combination -sd-hA+hD, hD⟩
      have h0 : e₀ = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (show (e₀-1)*A = 0 by linear_combination -sv)).resolve_right hA)
      have hDB : D = B := by simpa [h0] using su
      by_cases hB : B = 0
      · exact ⟨by linear_combination sr + e₂*hDB + e₂*hB, hB, hDB.trans hB⟩
      have h2 : e₂ = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (show (e₂-1)*B = 0 by linear_combination -sw)).resolve_right hB)
      have hAD : A = D := by simpa [h2] using sr
      have hB0 : B = 0 := by linear_combination -sd - hAD
      exact False.elim (hB hB0)
    exact ⟨(mul_eq_zero.mp hz.1).resolve_left (neg_ne_zero.mpr ha),
      (mul_eq_zero.mp hz.2.1).resolve_left (neg_ne_zero.mpr ha),
      (mul_eq_zero.mp hz.2.2).resolve_left (pow_ne_zero 2 ha)⟩
  · have hγ : γ = 0 :=
      (mul_eq_zero.mp (show (a-b)*γ = 0 by linear_combination sa-sb)).resolve_left
        (sub_ne_zero.mpr hab)
    have hα : α = 0 :=
      (mul_eq_zero.mp (show (b-a)*α = 0 by
        linear_combination sm-a*sa-(a*b-a^2)*hγ)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hab))
    exact ⟨hα, by linear_combination sa-hα-a*hγ, hγ⟩

/-- The pure `z³` coefficient kills the cubic multiaffine form. -/
theorem cubic_pullbacks_zero (a b δ e₀ : K) (hb : b ≠ 0)
    (h₀ : ∀ x y z, δ*z*(a*x+b*z)*(a*y+b*z) =
      e₀*(δ*y*(a*x+b*y)*(a*y+b*z))) : δ = 0 := by
  have hz := h₀ 0 0 1
  simp only [mul_zero, zero_add, mul_one, zero_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb)).resolve_right hb

open MvPolynomial

/-- Three-variable exponent vectors. -/
def exponent3 (r s t : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 r + Finsupp.single 1 s + Finsupp.single 2 t

/-- The eight squarefree monomials. -/
def cubeExponent : Fin 8 → (Fin 3 →₀ ℕ) :=
  ![exponent3 0 0 0, exponent3 1 0 0, exponent3 0 1 0, exponent3 0 0 1,
    exponent3 1 1 0, exponent3 1 0 1, exponent3 0 1 1, exponent3 1 1 1]

theorem exponent3_degree (r s t : ℕ) : (exponent3 r s t).degree = r+s+t := by
  simp [exponent3]

/-- Explicit reconstruction of a polynomial multiaffine in three variables. -/
theorem multiaffine3_expand (P : MvPolynomial (Fin 3) K)
    (hma : ∀ r, P.degreeOf r ≤ 1) :
    P = C (P.coeff (exponent3 0 0 0)) +
      C (P.coeff (exponent3 1 0 0))*X 0 +
      C (P.coeff (exponent3 0 1 0))*X 1 +
      C (P.coeff (exponent3 0 0 1))*X 2 +
      C (P.coeff (exponent3 1 1 0))*X 0*X 1 +
      C (P.coeff (exponent3 1 0 1))*X 0*X 2 +
      C (P.coeff (exponent3 0 1 1))*X 1*X 2 +
      C (P.coeff (exponent3 1 1 1))*X 0*X 1*X 2 := by
  classical
  have hs : P.support ⊆ Finset.univ.image cubeExponent := by
    intro m hm
    have h0 := (monomial_le_degreeOf 0 hm).trans (hma 0)
    have h1 := (monomial_le_degreeOf 1 hm).trans (hma 1)
    have h2 := (monomial_le_degreeOf 2 hm).trans (hma 2)
    have he : m = exponent3 (m 0) (m 1) (m 2) := by
      ext r
      fin_cases r <;> simp [exponent3]
    interval_cases a : m 0 <;> interval_cases b : m 1 <;> interval_cases c : m 2
    all_goals
      rw [he]
      apply Finset.mem_image.mpr
      first | exact ⟨0, Finset.mem_univ _, rfl⟩
            | exact ⟨1, Finset.mem_univ _, rfl⟩
            | exact ⟨2, Finset.mem_univ _, rfl⟩
            | exact ⟨3, Finset.mem_univ _, rfl⟩
            | exact ⟨4, Finset.mem_univ _, rfl⟩
            | exact ⟨5, Finset.mem_univ _, rfl⟩
            | exact ⟨6, Finset.mem_univ _, rfl⟩
            | exact ⟨7, Finset.mem_univ _, rfl⟩
  have hi : Function.Injective cubeExponent := by
    intro a b h
    have h0 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 0) h
    have h1 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) h
    have h2 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) h
    fin_cases a <;> fin_cases b
    all_goals first | rfl | solve
      | norm_num [cubeExponent, exponent3] at h0
      | norm_num [cubeExponent, exponent3] at h1
      | norm_num [cubeExponent, exponent3] at h2
  calc
    P = ∑ m ∈ Finset.univ.image cubeExponent, monomial m (P.coeff m) := by
      conv_lhs => rw [P.as_sum]
      exact Finset.sum_subset hs fun m _ hm ↦ by rw [notMem_support_iff.mp hm, monomial_zero]
    _ = _ := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hi h)]
      simp [Fin.sum_univ_succ, cubeExponent, exponent3, monomial_add_single,
        ← C_mul_X_eq_monomial]
      ring

/-- Positive homogeneous multiaffine forms in three variables have degree one, two, or three. -/
theorem multiaffine3_homogeneous (P : MvPolynomial (Fin 3) K) (d : ℕ)
    (hd : 1 ≤ d) (hn : P ≠ 0) (hh : P.IsHomogeneous d)
    (hma : ∀ r, P.degreeOf r ≤ 1) :
    (d = 1 ∧ ∃ α β γ, P = C α*X 0 + C β*X 1 + C γ*X 2) ∨
    (d = 2 ∧ ∃ α β γ, P = C α*X 0*X 1 + C β*X 0*X 2 + C γ*X 1*X 2) ∨
    (d = 3 ∧ ∃ δ, P = C δ*X 0*X 1*X 2) := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hn
  have hsum : m 0 + m 1 + m 2 = d := by
    have h := hh hm
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
    simpa [Fin.sum_univ_succ, add_assoc] using h
  have h0 := (monomial_le_degreeOf 0 (mem_support_iff.mpr hm)).trans (hma 0)
  have h1 := (monomial_le_degreeOf 1 (mem_support_iff.mpr hm)).trans (hma 1)
  have h2 := (monomial_le_degreeOf 2 (mem_support_iff.mpr hm)).trans (hma 2)
  have hb : d ≤ 3 := by omega
  have he := multiaffine3_expand P hma
  have hc (r s t : ℕ) (h : r+s+t ≠ d) : P.coeff (exponent3 r s t) = 0 :=
    hh.coeff_eq_zero (by simpa [exponent3_degree] using h)
  interval_cases d
  · left
    refine ⟨rfl, P.coeff (exponent3 1 0 0), P.coeff (exponent3 0 1 0), P.coeff (exponent3 0 0 1), ?_⟩
    simpa only [hc 0 0 0 (by decide), hc 1 1 0 (by decide), hc 1 0 1 (by decide), hc 0 1 1 (by decide), hc 1 1 1 (by decide), map_zero, zero_mul, zero_add, add_zero] using he
  · right; left
    refine ⟨rfl, P.coeff (exponent3 1 1 0), P.coeff (exponent3 1 0 1), P.coeff (exponent3 0 1 1), ?_⟩
    simpa only [hc 0 0 0 (by decide), hc 1 0 0 (by decide), hc 0 1 0 (by decide), hc 0 0 1 (by decide), hc 1 1 1 (by decide), map_zero, zero_mul, zero_add, add_zero] using he
  · right; right
    refine ⟨rfl, P.coeff (exponent3 1 1 1), ?_⟩
    simpa only [hc 0 0 0 (by decide), hc 1 0 0 (by decide), hc 0 1 0 (by decide), hc 0 0 1 (by decide), hc 1 1 0 (by decide), hc 1 0 1 (by decide), hc 0 1 1 (by decide), map_zero, zero_mul, zero_add, add_zero] using he

/-- A fixed generator of the unique consecutive linear line. -/
def consecutiveLine (a b : K) : MvPolynomial (Fin 3) K :=
  -(C b * X 0) + X 1 + C (b/a) * X 2

/-- Full three-variable form classification for (14), including equal/opposite lags. -/
theorem consecutive_form_classification (a b e₀ e₂ : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (he₀ : e₀ ≠ 0)
    (P : MvPolynomial (Fin 3) K) (d : ℕ) (hd : 1 ≤ d)
    (hn : P ≠ 0) (hh : P.IsHomogeneous d) (hma : ∀ r, P.degreeOf r ≤ 1)
    (h₀ : ∀ x y z, eval ![z, a*x+b*z, a*y+b*z] P =
      e₀ * eval ![y, a*x+b*y, a*y+b*z] P)
    (h₂ : ∀ x y z, eval ![x, a*x+b*y, a*x+b*z] P =
      e₂ * eval ![y, a*x+b*y, a*y+b*z] P) :
    d = 1 ∧ ∃ t, P = C t * consecutiveLine a b := by
  rcases multiaffine3_homogeneous P d hd hn hh hma with
    ⟨rfl, α, β, γ, hp⟩ | ⟨rfl, α, β, γ, hp⟩ | ⟨rfl, δ, hp⟩
  · have h₀' : ∀ x y z, linearValue α β γ z (a*x+b*z) (a*y+b*z) =
        e₀ * linearValue α β γ y (a*x+b*y) (a*y+b*z) := by
      simpa [hp, linearValue] using h₀
    have h₂' : ∀ x y z, linearValue α β γ x (a*x+b*y) (a*x+b*z) =
        e₂ * linearValue α β γ y (a*x+b*y) (a*y+b*z) := by
      simpa [hp, linearValue] using h₂
    obtain ⟨hα, hγ⟩ := linear_pullbacks_line a b α β γ e₀ e₂ ha hb h₀' h₂'
    have ea : α = -b*β := by linear_combination hα
    have eg : γ = (b/a)*β := by
      apply (mul_left_cancel₀ ha)
      field_simp
      linear_combination hγ-hα
    refine ⟨rfl, β, ?_⟩
    rw [hp, ea, eg]
    simp only [consecutiveLine, map_neg, map_mul]
    ring
  · have h₀' : ∀ x y z, quadraticValue α β γ z (a*x+b*z) (a*y+b*z) =
        e₀ * quadraticValue α β γ y (a*x+b*y) (a*y+b*z) := by
      simpa [hp, quadraticValue] using h₀
    have h₂' : ∀ x y z, quadraticValue α β γ x (a*x+b*y) (a*x+b*z) =
        e₂ * quadraticValue α β γ y (a*x+b*y) (a*y+b*z) := by
      simpa [hp, quadraticValue] using h₂
    obtain ⟨rfl, rfl, rfl⟩ := quadratic_pullbacks_zero a b α β γ e₀ e₂ ha hb he₀ h₀' h₂'
    exact False.elim (hn (by simpa using hp))
  · have h₀' : ∀ x y z, δ*z*(a*x+b*z)*(a*y+b*z) =
        e₀*(δ*y*(a*x+b*y)*(a*y+b*z)) := by
      simpa [hp] using h₀
    have hδ := cubic_pullbacks_zero a b δ e₀ hb h₀'
    exact False.elim (hn (by simpa [hδ] using hp))

/-- Coefficient covectors of the formal gradient; this avoids evaluation-point choices. -/
def gradientCoeff {σ : Type*} (P : MvPolynomial σ K) (m : σ →₀ ℕ) : σ → K :=
  fun r ↦ (pderiv r P).coeff m

/-- The coefficient version of the covector span of a polynomial. -/
def covectorSpan {σ : Type*} (P : MvPolynomial σ K) : Submodule K (σ → K) :=
  Submodule.span K (Set.range (gradientCoeff P))

/-- A positive homogeneous multiaffine form with a one-dimensional covector span is linear. -/
theorem degree_one_of_covectorSpan_le_one {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ K) (d : ℕ) (hd : 1 ≤ d) (hn : P ≠ 0)
    (hh : P.IsHomogeneous d) (hma : ∀ r, P.degreeOf r ≤ 1)
    (hw : Module.finrank K (covectorSpan P) ≤ 1) : d = 1 := by
  classical
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hn
  have hdeg : m.degree = d := by
    simpa only [Pi.one_def, ← Finsupp.degree_eq_weight_one] using hh hm
  have hle (r : σ) : m r ≤ 1 := (monomial_le_degreeOf r (mem_support_iff.mpr hm)).trans (hma r)
  have hm0 : m ≠ 0 := by intro h; simp [h] at hdeg; omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
  have hmj : m j = 1 := by have := Finsupp.mem_support_iff.mp hj; have := hle j; omega
  have hc (r : σ) : gradientCoeff P (m.erase r) ∈ covectorSpan P :=
    Submodule.subset_span ⟨m.erase r, rfl⟩
  have he (r : σ) (hr : m r = 1) : m.erase r + Finsupp.single r 1 = m := by
    ext s
    by_cases hs : s = r
    · subst s; simp [hr]
    · simp [Finsupp.erase_ne hs, Finsupp.single_eq_of_ne hs]
  have hjj : gradientCoeff P (m.erase j) j = P.coeff m := by
    simp [gradientCoeff, coeff_pderiv, he j hmj]
  have hjn : gradientCoeff P (m.erase j) ≠ 0 := by
    intro h
    exact hm (by simpa [h] using hjj.symm)
  have hdw : Module.finrank K (covectorSpan P) = 1 := by
    have hpos := Submodule.one_le_finrank_iff.mpr
      ((covectorSpan P).ne_bot_iff.mpr ⟨_, hc j, hjn⟩)
    omega
  have hsingle : covectorSpan P = K ∙ gradientCoeff P (m.erase j) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdw (hc j) hjn
  have hz (r s : σ) (hrs : r ≠ s) (hs : m s = 1) :
      gradientCoeff P (m.erase r) s = 0 := by
    rw [gradientCoeff, coeff_pderiv]
    have hcoeff : P.coeff (m.erase r + Finsupp.single s 1) = 0 := by
      by_contra hnz
      have hbound := (monomial_le_degreeOf s (mem_support_iff.mpr hnz)).trans (hma s)
      simp [Finsupp.erase_ne (Ne.symm hrs), hs] at hbound
    rw [hcoeff, zero_mul]
  have hothers (k : σ) (hkj : k ≠ j) : m k = 0 := by
    by_contra hkn
    have hmk : m k = 1 := by have := hle k; omega
    have hck := hc k
    rw [hsingle] at hck
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hck
    have hk := congrFun ht k
    have hkk : gradientCoeff P (m.erase k) k = P.coeff m := by
      simp [gradientCoeff, coeff_pderiv, he k hmk]
    rw [Pi.smul_apply, smul_eq_mul, hz j k (Ne.symm hkj) hmk, mul_zero, hkk] at hk
    exact hm hk.symm
  have heq : m = Finsupp.single j 1 := by
    ext r
    by_cases hr : r = j
    · subst r; simp [hmj]
    · simp [hothers r hr, Finsupp.single_eq_of_ne hr]
  simpa [heq] using hdeg.symm

/-- Total exponent in variables outside the retained coordinates. -/
def outsideDegree {σ τ : Type*} [Fintype τ] (f : σ → τ) (m : τ →₀ ℕ) : ℕ := by
  classical
  exact ∑ r, if r ∈ Set.range f then 0 else m r

theorem outsideDegree_add {σ τ : Type*} [Fintype τ] (f : σ → τ) (m n : τ →₀ ℕ) :
    outsideDegree f (m+n) = outsideDegree f m + outsideDegree f n := by
  classical
  simp only [outsideDegree, ← Finset.sum_add_distrib, Finsupp.add_apply]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

open scoped Classical in
theorem outsideDegree_single {σ τ : Type*} [Fintype τ] (f : σ → τ) (r : τ) :
    outsideDegree f (Finsupp.single r 1) = if r ∈ Set.range f then 0 else 1 := by
  classical
  unfold outsideDegree
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    simp [Finsupp.single_eq_of_ne hb]
  · simp

/-- Injectivity on covectors ensures that restriction really preserves a nonzero polynomial.
The proof uses induction on the omitted-variable degree, rather than assuming that setting
omitted coordinates to zero preserves the leading form. -/
theorem restriction_ne_zero [CharZero K] {σ τ : Type*} [Fintype τ]
    (f : σ → τ) (hf : Function.Injective f) (P : MvPolynomial τ K) (hn : P ≠ 0)
    (hi : Set.InjOn (fun U : τ → K ↦ U ∘ f) (covectorSpan P)) :
    P.killCompl hf ≠ 0 := by
  classical
  intro hp
  apply hn
  ext m
  change P.coeff m = 0
  suffices ∀ n (m : τ →₀ ℕ), outsideDegree f m = n → P.coeff m = 0 from
    this _ m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    by_cases hz : outsideDegree f m = 0
    · have hs : ↑m.support ⊆ Set.range f := by
        intro j hj
        by_contra hjo
        have hle := Finset.single_le_sum (fun r (_ : r ∈ (Finset.univ : Finset τ)) ↦
          Nat.zero_le (if r ∈ Set.range f then 0 else m r)) (Finset.mem_univ j)
        change (if j ∈ Set.range f then 0 else m j) ≤ outsideDegree f m at hle
        rw [ite_eq_right hjo, hz] at hle
        exact Finsupp.mem_support_iff.mp hj (Nat.eq_zero_of_le_zero hle)
      have he := m.mapDomain_comapDomain f hf hs
      have hc := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff (m.comapDomain f hf.injOn)) hp
      rw [coeff_killCompl, he] at hc
      exact hc
    · have hex : ∃ j, j ∉ Set.range f ∧ m j ≠ 0 := by
        by_contra h
        push Not at h
        apply hz
        apply Finset.sum_eq_zero
        intro j _
        split_ifs with hj
        · rfl
        · exact h j hj
      obtain ⟨j, hj, hmj⟩ := hex
      let t := m - Finsupp.single j 1
      have ht : t + Finsupp.single j 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmj))
      have hdeg : outsideDegree f t + 1 = outsideDegree f m := by
        conv_rhs => rw [← ht, outsideDegree_add, outsideDegree_single, ite_eq_right hj]
      have hg : gradientCoeff P t ∘ f = 0 := by
        funext r
        have hc : P.coeff (t + Finsupp.single (f r) 1) = 0 := by
          apply ih (outsideDegree f t) (by omega)
          rw [outsideDegree_add, outsideDegree_single, ite_eq_left ⟨r, rfl⟩, add_zero]
        simp [gradientCoeff, coeff_pderiv, hc]
      have hmem : gradientCoeff P t ∈ covectorSpan P := Submodule.subset_span ⟨t, rfl⟩
      have he := hi hmem (covectorSpan P).zero_mem hg
      have hc := congrFun he j
      rw [gradientCoeff, coeff_pderiv, ht, Pi.zero_apply] at hc
      exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero (t j))

/-- Coordinate restriction preserves the exact homogeneous degree. -/
theorem restriction_homogeneous {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial τ K) (d : ℕ) (hh : P.IsHomogeneous d) :
    (P.killCompl hf).IsHomogeneous d := by
  intro m hm
  rw [coeff_killCompl] at hm
  have h := hh hm
  simpa only [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_mapDomain] using h

/-- Coordinate restriction preserves multiaffinity (the squarefree-monomial condition). -/
theorem restriction_multiaffine {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial τ K) (hma : ∀ r, P.degreeOf r ≤ 1) :
    ∀ r, (P.killCompl hf).degreeOf r ≤ 1 := by
  intro r
  apply degreeOf_le_iff.mpr
  intro m hm
  have hc : P.coeff (m.mapDomain f) ≠ 0 := by
    simpa only [coeff_killCompl] using mem_support_iff.mp hm
  have hb := (monomial_le_degreeOf (f r) (mem_support_iff.mpr hc)).trans (hma (f r))
  simpa only [Finsupp.mapDomain_apply_of_injective hf] using hb

/-- All coefficients of the gradient vanish in a missing variable only if that variable is absent. -/
theorem notMem_vars_of_covectors_zero [CharZero K] {σ : Type*}
    (P : MvPolynomial σ K) (r : σ)
    (hz : ∀ U ∈ covectorSpan P, U r = 0) : r ∉ P.vars := by
  classical
  intro hr
  obtain ⟨m, hm, hrm⟩ := mem_vars_iff_mem_support r |>.mp hr
  have hmpos := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hrm)
  let t := m - Finsupp.single r 1
  have ht : t + Finsupp.single r 1 = m := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr hmpos)
  have hc := hz (gradientCoeff P t) (Submodule.subset_span ⟨t, rfl⟩)
  rw [gradientCoeff, coeff_pderiv, ht] at hc
  exact mem_support_iff.mp hm
    ((mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero (t r)))

/-- The variables of a restriction come from variables of the original polynomial. -/
theorem vars_restriction_subset {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial τ K) : ∀ r ∈ (P.killCompl hf).vars, f r ∈ P.vars := by
  classical
  intro r hr
  obtain ⟨m, hm, hrm⟩ := mem_vars_iff_mem_support r |>.mp hr
  apply (mem_vars_iff_mem_support (f r)).mpr
  refine ⟨m.mapDomain f, ?_, ?_⟩
  · apply mem_support_iff.mpr
    simpa only [coeff_killCompl] using mem_support_iff.mp hm
  · simpa only [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hf] using
      Finsupp.mem_support_iff.mp hrm

/-- Restriction is confined to any coordinate subspace containing its projected covectors. -/
theorem restriction_vars_subset [CharZero K] {σ τ : Type*}
    (f : σ → τ) (hf : Function.Injective f) (P : MvPolynomial τ K) (S : Finset σ)
    (hs : ∀ U ∈ covectorSpan P, ∀ r, r ∉ S → U (f r) = 0) :
    (P.killCompl hf).vars ⊆ S := by
  intro r hr
  by_contra hn
  exact notMem_vars_of_covectors_zero P (f r) (fun U hU ↦ hs U hU r hn)
    (vars_restriction_subset f hf P r hr)

/-- A nonconsecutive common-image projection forces the original form to be linear. -/
theorem nonconsec_degree_one (a b : K) (ha : a ≠ 0) (k : Fin 4) (hk : k = 2 ∨ k = 3)
    (P : MvPolynomial (Fin 15) K) (d : ℕ) (hd : 1 ≤ d) (hn : P ≠ 0)
    (hh : P.IsHomogeneous d) (hma : ∀ r, P.degreeOf r ≤ 1)
    (π : (Fin 15 → K) →ₗ[K] (Fin 10 → K))
    (hi : Set.InjOn π (covectorSpan P))
    (hc : CommonImage (fun p ↦ if p = 0 then a else if p = k then b else 0)
      ((covectorSpan P).map π) 0) : d = 1 := by
  apply degree_one_of_covectorSpan_le_one P d hd hn hh hma
  apply (finrank_le_projection π (covectorSpan P) hi).trans
  apply nonconsec_finrank a b ha k hk
  intro U hU i
  exact commonImage_supported_all (by intro p hp; simp_all) hc i hU

/-- The primal map paired with formula (13). -/
def faceAct (g : Fin 4 → K) (i : Fin 5) (x : Fin 10 → K) : Fin 10 → K :=
  fun r ↦ ∑ c, dual g i (Pi.single r 1) c * x c

/-- Inputs on the three triangle columns for a consecutive support. -/
def triangleInput (j : Fin 2) (x y z : K) : Fin 10 → K :=
  if j = 0 then ![x,y,0,0,z,0,0,0,0,0] else ![0,0,0,0,x,y,0,z,0,0]

/-- Read the three surviving triangle output coordinates. -/
def triangleRead (j : Fin 2) (v : Fin 10 → K) : Fin 3 → K :=
  if j = 0 then ![v 0, v 6, v 7] else ![v 3, v 7, v 8]

/-- Formula (14) is exactly the primal restriction of formula (13). -/
theorem triangle_pullbacks (a b x y z : K) (j : Fin 2) (s : Fin 3) :
    triangleRead j (faceAct (fun p ↦ if p.val = j.val then a
      else if p.val = j.val+1 then b else 0)
      ⟨j.val+s.val, by omega⟩ (triangleInput j x y z)) =
    (if s = 0 then ![z,a*x+b*z,a*y+b*z]
     else if s = 1 then ![y,a*x+b*y,a*y+b*z]
     else ![x,a*x+b*y,a*x+b*z]) := by
  fin_cases j <;> fin_cases s <;> ext r <;> fin_cases r <;>
    simp [triangleRead, triangleInput, faceAct, Fin.sum_univ_succ, dual, missingPair,
      localIndex, faceIndex, leftLag, rightLag, lagSlot, Pi.single_apply]

/-- A nonzero homogeneous component of least degree. -/
def Lowest {σ : Type*} (P : MvPolynomial σ K) (d : ℕ) : Prop :=
  homogeneousComponent d P ≠ 0 ∧ ∀ n < d, homogeneousComponent n P = 0

theorem exists_lowest {σ : Type*} (P : MvPolynomial σ K) (hn : P ≠ 0) :
    ∃ d, Lowest P d := by
  classical
  have hex : ∃ d, homogeneousComponent d P ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (by
      rw [← sum_homogeneousComponent P]
      exact Finset.sum_eq_zero fun d _ ↦ h d)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun n hn ↦
    not_not.mp (Nat.find_min hex hn)⟩

/-- Cancellation in a two-dimensional polynomial pencil whose lowest forms share a line. -/
theorem pencil_common_line_false {σ : Type*} (A B L : MvPolynomial σ K)
    (hind : ∀ s t : K, C s*A + C t*B = 0 → s = 0 ∧ t = 0)
    (hline : ∀ s t d, Lowest (C s*A + C t*B) d →
      d = 1 ∧ ∃ u, homogeneousComponent d (C s*A + C t*B) = C u*L) : False := by
  have hA : A ≠ 0 := by
    intro hz
    exact one_ne_zero (hind 1 0 (by simp [hz])).1
  have hB : B ≠ 0 := by
    intro hz
    exact one_ne_zero (hind 0 1 (by simp [hz])).2
  obtain ⟨dA, hLA⟩ := exists_lowest A hA
  obtain ⟨dB, hLB⟩ := exists_lowest B hB
  have hcA := hline 1 0 dA (by simpa using hLA)
  have hcB := hline 0 1 dB (by simpa using hLB)
  obtain ⟨rfl, a, ha⟩ := hcA
  obtain ⟨rfl, b, hb⟩ := hcB
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] at ha hb
  have han : a ≠ 0 := by
    intro hz
    exact hLA.1 (by simpa [hz] using ha)
  have hn : C b*A + C (-a)*B ≠ 0 := by
    intro hz
    exact han (neg_eq_zero.mp (hind b (-a) hz).2)
  obtain ⟨d, hl⟩ := exists_lowest _ hn
  obtain ⟨rfl, _⟩ := hline b (-a) d hl
  apply hl.1
  rw [map_add, homogeneousComponent_C_mul, homogeneousComponent_C_mul, ha, hb, map_neg]
  ring

/-- Homogeneous components preserve the squarefree-monomial bounds. -/
theorem homogeneousComponent_multiaffine {σ : Type*} (P : MvPolynomial σ K)
    (hma : ∀ r, P.degreeOf r ≤ 1) (d : ℕ) :
    ∀ r, (homogeneousComponent d P).degreeOf r ≤ 1 := by
  intro r
  apply degreeOf_le_iff.mpr
  intro m hm
  exact (monomial_le_degreeOf r ((Finset.mem_filter.mp
    (by simpa only [support_homogeneousComponent] using hm)).1)).trans (hma r)

/-- The consecutive pencil obstruction after the three-variable projection has been justified. -/
theorem consecutive_pencil_false (a b e₀ e₂ : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (he₀ : e₀ ≠ 0) (A B : MvPolynomial (Fin 3) K)
    (hind : ∀ s t : K, C s*A + C t*B = 0 → s = 0 ∧ t = 0)
    (hA : ∀ r, A.degreeOf r ≤ 1) (hB : ∀ r, B.degreeOf r ≤ 1)
    (hzero : A.coeff 0 = 0 ∧ B.coeff 0 = 0)
    (h₀ : ∀ s t d, Lowest (C s*A + C t*B) d → ∀ x y z,
      eval ![z,a*x+b*z,a*y+b*z] (homogeneousComponent d (C s*A + C t*B)) =
        e₀ * eval ![y,a*x+b*y,a*y+b*z] (homogeneousComponent d (C s*A + C t*B)))
    (h₂ : ∀ s t d, Lowest (C s*A + C t*B) d → ∀ x y z,
      eval ![x,a*x+b*y,a*x+b*z] (homogeneousComponent d (C s*A + C t*B)) =
        e₂ * eval ![y,a*x+b*y,a*y+b*z] (homogeneousComponent d (C s*A + C t*B))) :
    False := by
  apply pencil_common_line_false A B (consecutiveLine a b) hind
  intro s t d hd
  have hpma : ∀ r, (C s*A + C t*B).degreeOf r ≤ 1 := by
    intro r
    exact (degreeOf_add_le r _ _).trans (max_le
      ((degreeOf_C_mul_le A r s).trans (hA r)) ((degreeOf_C_mul_le B r t).trans (hB r)))
  have hp0 : (C s*A + C t*B).coeff 0 = 0 := by simp [hzero.1, hzero.2]
  have hpos : 1 ≤ d := by
    by_contra h
    have hz : d = 0 := by omega
    exact hd.1 (by rw [hz, homogeneousComponent_zero, hp0, map_zero])
  exact consecutive_form_classification a b e₀ e₂ ha hb he₀ _ d hpos hd.1
    (homogeneousComponent_isHomogeneous _ _) (homogeneousComponent_multiaffine _ hpma d)
    (h₀ s t d hd) (h₂ s t d hd)

/-- A restriction determines every polynomial whose coefficient covectors lie in one fixed space. -/
theorem restriction_injective [CharZero K] {σ τ : Type*} [Fintype τ]
    (f : σ → τ) (hf : Function.Injective f) (W : Submodule K (τ → K))
    (hi : Set.InjOn (fun U : τ → K ↦ U ∘ f) W)
    (P Q : MvPolynomial τ K) (hP : covectorSpan P ≤ W) (hQ : covectorSpan Q ≤ W)
    (he : P.killCompl hf = Q.killCompl hf) : P = Q := by
  by_contra hn
  have hs : covectorSpan (P-Q) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    have hg : gradientCoeff (P-Q) m = gradientCoeff P m - gradientCoeff Q m := by
      funext r
      simp [gradientCoeff]
    rw [hg]
    exact W.sub_mem (hP (Submodule.subset_span ⟨m, rfl⟩))
      (hQ (Submodule.subset_span ⟨m, rfl⟩))
  exact restriction_ne_zero f hf (P-Q) (sub_ne_zero.mpr hn) (hi.mono hs)
    (by rw [map_sub, he, sub_self])

end IntegrableSystems.BHCC.GlobalO1Branch2W2.TwoLagProjection

end
