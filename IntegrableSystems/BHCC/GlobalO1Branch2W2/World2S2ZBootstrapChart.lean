/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksFinal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Normals

/-!
# The alternative N12 private coordinates

The source coordinates are partitioned into eleven direct coordinates, four private
coordinates `y2,y034,y024,y023`, and eleven fibre coordinates. Companion profiles retain
the dependence on `y2` in faces 3 and 4. The coefficient pencils below use the actual
polynomial `Q`, rather than independent formal coefficients.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal UnitLinks
open Function hiding eval
variable {K : Type*} [Field K] [Infinite K]

/-- The eleven direct columns of upper face one, in `v4Low` order. -/
def n12DirectColumn : Fin 11 → Fin 26 := ![2, 6, 10, 11, 12, 24, 23, 22, 18, 17, 16]

/-- The retained coordinates `ye,y0,y3,y4,y02,y03,y04,y23,y24,y34,y234`. -/
def n12FibreColumn : Fin 11 → Fin 26 := ![0, 1, 4, 5, 7, 8, 9, 13, 14, 15, 25]

/-- The new chart's finite coordinate permutation. -/
def n12Column : ChartIndex → Fin 26
  | .inl r => n12DirectColumn r
  | .inr (.inl q) => n12PrivateColumn q
  | .inr (.inr r) => n12FibreColumn r

/-- The inverse classification of all 26 initial coordinates. -/
def n12Index : Fin 26 → ChartIndex := ![
  .inr (.inr 0), .inr (.inr 1), .inl 0, .inr (.inl 0),
  .inr (.inr 2), .inr (.inr 3), .inl 1, .inr (.inr 4),
  .inr (.inr 5), .inr (.inr 6), .inl 2, .inl 3, .inl 4,
  .inr (.inr 7), .inr (.inr 8), .inr (.inr 9), .inl 10, .inl 9, .inl 8,
  .inr (.inl 3), .inr (.inl 2), .inr (.inl 1), .inl 7, .inl 6, .inl 5,
  .inr (.inr 10)]

theorem n12_index_column : ∀ i : ChartIndex, n12Index (n12Column i) = i := by decide

theorem n12_column_index : ∀ j : Fin 26, n12Column (n12Index j) = j := by decide

/-- Every initial coordinate occurs once in the alternative chart. -/
def n12CoordinateEquiv : ChartIndex ≃ Fin 26 where
  toFun := n12Column
  invFun := n12Index
  left_inv := n12_index_column
  right_inv := n12_column_index

/-- Assign direct/fibre values and four separate private values. -/
def n12Fill {R : Type*} (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) : Fin 26 → R :=
  fun j ↦ match n12Index j with
  | .inl r => w (.inl r)
  | .inr (.inl q) => u q
  | .inr (.inr r) => w (.inr r)

@[simp] theorem n12Fill_direct {R : Type*} (w : (Fin 11 ⊕ Fin 11) → R)
    (u : Fin 4 → R) (r : Fin 11) : n12Fill w u (n12DirectColumn r) = w (.inl r) := by
  have h := n12_index_column (.inl r)
  simp only [n12Column] at h
  simp only [n12Fill, h]

@[simp] theorem n12Fill_private {R : Type*} (w : (Fin 11 ⊕ Fin 11) → R)
    (u : Fin 4 → R) (q : Fin 4) : n12Fill w u (n12PrivateColumn q) = u q := by
  have h := n12_index_column (.inr (.inl q))
  simp only [n12Column] at h
  simp only [n12Fill, h]

@[simp] theorem n12Fill_fibre {R : Type*} (w : (Fin 11 ⊕ Fin 11) → R)
    (u : Fin 4 → R) (r : Fin 11) : n12Fill w u (n12FibreColumn r) = w (.inr r) := by
  have h := n12_index_column (.inr (.inr r))
  simp only [n12Column] at h
  simp only [n12Fill, h]

/-- The four lower faces used by upper face one. -/
def n12Companion : Fin 4 → Fin 5 := ![0, 2, 3, 4]

/-- Genuine single slots: `s1` in lower face zero, then `l1` in the other three. -/
def n12PrivateSlot (q : Fin 4) : Vertex 4 := if q = 0 then singV 1 else lagW3 1

theorem n12_private_slot_ne_top : ∀ q : Fin 4, n12PrivateSlot q ≠ top4V := by decide

/-- A lower profile, with the top slot set to zero. -/
def n12Lower {R : Type*} [Zero R] (y : Fin 26 → R) (m : Fin 5) : Vertex 4 → R :=
  fun v ↦ (v5InitIdx (Fin.insertNth m false v)).elim 0 y

/-- Before solving companion `q`, retain the first private coordinate in its coefficients. -/
def n12Base {R : Type*} [Zero R] (w : (Fin 11 ⊕ Fin 11) → R)
    (u0 : R) (q : Fin 4) : Vertex 4 → R :=
  n12Lower (n12Fill w ![if q = 0 then 0 else u0, 0, 0, 0]) (n12Companion q)

/-- Full enumeration of the triangular dependence of the lower profiles. -/
theorem n12_lower_fill {R : Type*} [Zero R] (w : (Fin 11 ⊕ Fin 11) → R)
    (u : Fin 4 → R) (q : Fin 4) :
    n12Lower (n12Fill w u) (n12Companion q) =
      update (n12Base w (u 0) q) (n12PrivateSlot q) (u q) := by
  funext v
  by_cases hv : v = n12PrivateSlot q
  · rw [hv, update_self]
    fin_cases q <;> rfl
  · rw [update_of_ne hv]
    have hcases : ∀ v : Vertex 4, (∃ r : Fin 15, v = v4Low r) ∨ v = top4V := by
      decide
    rcases hcases v with ⟨r, rfl⟩ | rfl
    · fin_cases q <;> fin_cases r <;> first | rfl | exact (hv (by decide)).elim
    · fin_cases q <;> rfl

theorem n12_base_private_zero {R : Type*} [Zero R] (w : (Fin 11 ⊕ Fin 11) → R)
    (u0 : R) (q : Fin 4) : n12Base w u0 q (n12PrivateSlot q) = 0 := by
  fin_cases q <;> rfl

omit [Infinite K] in
theorem n12_base_first (w : (Fin 11 ⊕ Fin 11) → K) (u0 : K) :
    n12Base w u0 0 = n12Base w 0 0 := rfl

/-- The actual bilinear coefficients in the private slot and top. -/
structure N12Pencil (K : Type*) where
  a : K
  b : K
  c : K
  d : K

/-- Substitute the retained lower data into the four coefficient polynomials. -/
def n12Pencil (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → K)
    (u0 : K) (q : Fin 4) : N12Pencil K where
  a := eval (n12Base w u0 q) (pderiv (n12PrivateSlot q) (pderiv top4V Q))
  b := eval (n12Base w u0 q) (pderiv (n12PrivateSlot q) (killVarBT top4V Q))
  c := eval (n12Base w u0 q) (pderiv top4V Q)
  d := eval (n12Base w u0 q) (killVarBT top4V Q)

/-- Actual lower slopes agree with the private affine pencils. -/
theorem n12_lower_slope {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (q : Fin 4) :
    eval (n12Lower (n12Fill w u) (n12Companion q)) (pderiv top4V Q) =
      (n12Pencil Q w (u 0) q).a * u q + (n12Pencil Q w (u 0) q).c := by
  rw [n12_lower_fill]
  have hp : (pderiv top4V Q).degreeOf (n12PrivateSlot q) ≤ 1 :=
    (pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _)
  have he := eval₂_affine_update (R := K) hp (n12Base w (u 0) q) (u q)
  have hz : update (n12Base w (u 0) q) (n12PrivateSlot q) 0 =
      n12Base w (u 0) q :=
    update_eq_self_iff.mpr (n12_base_private_zero w (u 0) q).symm
  rw [hz] at he
  simpa only [Algebra.algebraMap_self, eval₂_id, n12Pencil, mul_comm, add_comm] using he

/-- Actual lower constants agree with the same private affine pencils. -/
theorem n12_lower_constant {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (q : Fin 4) :
    eval (n12Lower (n12Fill w u) (n12Companion q)) (killVarBT top4V Q) =
      (n12Pencil Q w (u 0) q).b * u q + (n12Pencil Q w (u 0) q).d := by
  rw [n12_lower_fill]
  have hp : (killVarBT top4V Q).degreeOf (n12PrivateSlot q) ≤ 1 :=
    (GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _)
  have he := eval₂_affine_update (R := K) hp (n12Base w (u 0) q) (u q)
  have hz : update (n12Base w (u 0) q) (n12PrivateSlot q) 0 =
      n12Base w (u 0) q :=
    update_eq_self_iff.mpr (n12_base_private_zero w (u 0) q).symm
  rw [hz] at he
  simpa only [Algebra.algebraMap_self, eval₂_id, n12Pencil, mul_comm, add_comm] using he

/-- The private discriminants of the actual polynomial are the pencil determinants. -/
theorem n12_lower_discriminant {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (q : Fin 4) :
    eval (n12Lower (n12Fill w u) (n12Companion q))
        (privateDisc Q (n12PrivateSlot q) top4V) =
      (n12Pencil Q w (u 0) q).b * (n12Pencil Q w (u 0) q).c -
        (n12Pencil Q w (u 0) q).a * (n12Pencil Q w (u 0) q).d := by
  rw [n12_lower_fill]
  have he := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
    (privateDisc_degree_private hMA (n12_private_slot_ne_top q))
    (f := update (n12Base w (u 0) q) (n12PrivateSlot q) (u q))
    (g := n12Base w (u 0) q) (fun v hv ↦ update_of_ne hv _ _)
  simp only [eval₂_id] at he
  rw [he, privateDisc_eq_free (hMA top4V) (n12_private_slot_ne_top q)]
  simp only [map_sub, map_mul, n12Pencil]
  ring

/-- Recover all retained coordinates from any source tuple. -/
def n12Retained {R : Type*} (y : Fin 26 → R) : (Fin 11 ⊕ Fin 11) → R
  | .inl r => y (n12DirectColumn r)
  | .inr r => y (n12FibreColumn r)

/-- Splitting into retained and private coordinates loses no information. -/
theorem n12_fill_retained {R : Type*} (y : Fin 26 → R) :
    n12Fill (n12Retained y) (fun q ↦ y (n12PrivateColumn q)) = y := by
  funext j
  have he := congrArg y (n12_column_index j)
  cases hi : n12Index j with
  | inl r => simpa only [n12Fill, hi, n12Retained, n12Column] using he
  | inr i =>
    cases i with
    | inl q => simpa only [n12Fill, hi, n12Retained, n12Column] using he
    | inr r => simpa only [n12Fill, hi, n12Retained, n12Column] using he

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
