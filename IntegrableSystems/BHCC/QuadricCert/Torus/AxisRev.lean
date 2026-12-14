module

public import IntegrableSystems.BHCC.QuadricCert.Torus.TorusCommon

/-!
# Coordinate-reversal symmetry (`Fin.rev`) for `Consistent5` and `quadPoly`

Reversing the coordinate order `i ↦ i.rev` on the `4`-cube (`0 ↔ 3, 1 ↔ 2`) is an exact
automorphism of `Consistent5` (induced by `Fin.rev` on the `5`-cube) and maps
`quadPoly r h` to `quadPoly (r ∘ Fin.rev) (h ∘ revPair)`, preserving the Möbius Hessian
direction `mobiusH`.

This reduces Chart 3 (`r 3 + 1 ≠ 0`) directly to Chart 0 (`r 0 + 1 ≠ 0`) and Chart 1
(`r 1 + 1 ≠ 0`) directly to Chart 2 (`r 2 + 1 ≠ 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.Torus

open Cube MvPolynomial

/-- Coordinate reversal on vertices of the `4`-cube. -/
def revV4 (v : Vertex 4) : Vertex 4 := fun i ↦ v i.rev

/-- Coordinate reversal on vertices of the `5`-cube. -/
def revV5 (v : Vertex 5) : Vertex 5 := fun i ↦ v i.rev

@[simp] theorem revV4_revV4 (v : Vertex 4) : revV4 (revV4 v) = v := by
  funext i; simp [revV4]

@[simp] theorem revV5_revV5 (v : Vertex 5) : revV5 (revV5 v) = v := by
  funext i; simp [revV5]

private theorem weight_revV5 (v : Vertex 5) : weight (revV5 v) = weight v := by
  unfold weight revV5
  refine Finset.card_bij (fun i _ ↦ i.rev) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ h
    exact Fin.rev_injective h
  · intro j hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

/-- Equivalence on `InitialVertex 4` induced by `Fin.rev`. -/
def revInit : InitialVertex 4 ≃ InitialVertex 4 where
  toFun u := ⟨revV5 u.1, by rw [weight_revV5]; exact u.2⟩
  invFun u := ⟨revV5 u.1, by rw [weight_revV5]; exact u.2⟩
  left_inv u := Subtype.ext (revV5_revV5 u.1)
  right_inv u := Subtype.ext (revV5_revV5 u.1)

private theorem succAbove_rev_eq (i : Fin 5) (k : Fin 4) :
    (i.rev.succAbove k).rev = i.succAbove k.rev := by
  revert i k; decide

private theorem revV5_insertNth (i : Fin 5) (b : Bool) (v : Vertex 4) :
    revV5 (Fin.insertNth i b v) = Fin.insertNth i.rev b (revV4 v) := by
  funext j
  refine Fin.succAboveCases i.rev ?_ ?_ j
  · simp [revV5]
  · intro k
    simp only [revV5, succAbove_rev_eq, Fin.insertNth_apply_succAbove, revV4]

private theorem satisfiesFaces_rev_iff {K : Type*} [Field K]
    (Q : (Vertex 4 → K) → K) (p : Fin 5 → Unit) (f : Vertex 5 → K) :
    SatisfiesFaces (equation (fun g ↦ Q (fun v ↦ g (revV4 v)))) p f ↔
      SatisfiesFaces (equation Q) p (fun w ↦ f (revV5 w)) := by
  constructor
  · intro hf i b
    have h := hf i.rev b
    change Q (fun v ↦ f (Fin.insertNth i.rev b (revV4 v))) = 0 at h
    change Q (fun v ↦ f (revV5 (Fin.insertNth i b v))) = 0
    simpa only [revV5_insertNth] using h
  · intro hf i b
    have h := hf i.rev b
    change Q (fun v ↦ f (revV5 (Fin.insertNth i.rev b v))) = 0 at h
    change Q (fun v ↦ f (Fin.insertNth i b (revV4 v))) = 0
    simpa only [revV5_insertNth, Fin.rev_rev] using h

/-- `Consistent5` is invariant under coordinate reversal `revV4`. -/
theorem consistent5_rev {K : Type*} [Field K] {Q : (Vertex 4 → K) → K}
    (hc : Consistent5 Q) :
    Consistent5 (fun g ↦ Q (fun v ↦ g (revV4 v))) := by
  rcases hc with ⟨P, ⟨a0, ha0⟩, hcons⟩
  refine ⟨MvPolynomial.rename revInit P, ⟨a0 ∘ revInit.symm, ?_⟩, ?_⟩
  · rw [eval_rename]
    have hcomp : (a0 ∘ revInit.symm) ∘ revInit = a0 := by funext u; simp
    simpa [hcomp] using ha0
  · intro p a ha
    rw [eval_rename] at ha
    obtain ⟨g, ⟨hg_init, hg_faces⟩, hg_uniq⟩ := hcons p (a ∘ revInit) ha
    refine ⟨fun w ↦ g (revV5 w), ⟨?_, ?_⟩, ?_⟩
    · intro u
      have hu := hg_init (revInit u)
      simpa [revInit] using hu
    · rw [satisfiesFaces_rev_iff]
      simpa [revV5_revV5] using hg_faces
    · intro f' ⟨hf'_init, hf'_faces⟩
      have hg' : (fun w ↦ f' (revV5 w)) = g := by
        refine hg_uniq (fun w ↦ f' (revV5 w)) ⟨?_, (satisfiesFaces_rev_iff Q p f').mp hf'_faces⟩
        intro u
        have hu := hf'_init (revInit u)
        simpa [revInit] using hu
      funext w
      have hw := congrFun hg' (revV5 w)
      simpa [revV5_revV5] using hw

/-- Bit-index reversal on `Fin 16`. -/
def revBit (v : Fin 16) : Fin 16 := vtxBit (revV4 (vtx v))

theorem vtx_revBit (v : Fin 16) : vtx (revBit v) = revV4 (vtx v) :=
  vtx_vtxBit (revV4 (vtx v))

theorem revBit_revBit (v : Fin 16) : revBit (revBit v) = v := by
  revert v; decide

/-- Equivalence `Fin 16 ≃ Fin 16` given by `revBit`. -/
def revBitEquiv : Fin 16 ≃ Fin 16 where
  toFun := revBit
  invFun := revBit
  left_inv := revBit_revBit
  right_inv := revBit_revBit

/-- Induced involution on the `120` unordered pairs of `4`-cube vertices. -/
def revPair (k : Fin 120) : Fin 120 :=
  let p := pairOf k
  let a := revBit p.1
  let b := revBit p.2
  if a < b then pairIdx a b else pairIdx b a

theorem revPair_revPair (k : Fin 120) : revPair (revPair k) = k := by
  have hall : ∀ k : Fin 120, revPair (revPair k) = k := by decide +kernel
  exact hall k

theorem pairOf_revPair (k : Fin 120) :
    pairOf (revPair k) = (revBit (pairOf k).1, revBit (pairOf k).2) ∨
      pairOf (revPair k) = (revBit (pairOf k).2, revBit (pairOf k).1) := by
  have hall : ∀ k : Fin 120,
      pairOf (revPair k) = (revBit (pairOf k).1, revBit (pairOf k).2) ∨
        pairOf (revPair k) = (revBit (pairOf k).2, revBit (pairOf k).1) := by
    decide +kernel
  exact hall k

/-- Equivalence `Fin 120 ≃ Fin 120` given by `revPair`. -/
def revPairEquiv : Fin 120 ≃ Fin 120 where
  toFun := revPair
  invFun := revPair
  left_inv := revPair_revPair
  right_inv := revPair_revPair

theorem segreGrad_rev {K : Type*} [CommRing K] (r : Fin 4 → K) (v : Fin 16) :
    segreGrad (fun i ↦ r i.rev) v = segreGrad r (revBit v) := by
  unfold segreGrad
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, vtx_revBit, revV4, Fin.rev_rev]

theorem polyFn_quadPoly_rev {K : Type*} [Field K]
    (r : Fin 4 → K) (h : Fin 120 → K) :
    polyFn (quadPoly (fun i ↦ r i.rev) (fun k ↦ h (revPair k))) =
      fun f ↦ polyFn (quadPoly r h) (fun v ↦ f (revV4 v)) := by
  funext f
  rw [polyFn_quadPoly, polyFn_quadPoly]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv revBitEquiv _ _ fun v ↦ ?_
    simp only [revBitEquiv, Equiv.coe_fn_mk, segreGrad_rev, vtx_revBit, revV4_revV4]
  · refine Fintype.sum_equiv revPairEquiv _ _ fun k ↦ ?_
    simp only [revPairEquiv, Equiv.coe_fn_mk]
    rcases pairOf_revPair k with hp | hp
    · rw [hp, vtx_revBit, vtx_revBit, revV4_revV4, revV4_revV4]
    · rw [hp, vtx_revBit, vtx_revBit, revV4_revV4, revV4_revV4]; ring

theorem mobiusH_rev {K : Type*} [CommRing K] (r : Fin 4 → K) (k : Fin 120) :
    mobiusH (fun i ↦ r i.rev) (revPair k) = mobiusH r k := by
  unfold mobiusH
  rcases pairOf_revPair k with hp | hp
  · rw [hp, segreGrad_rev, segreGrad_rev, revBit_revBit, revBit_revBit]
  · rw [hp, segreGrad_rev, segreGrad_rev, revBit_revBit, revBit_revBit, add_comm]

/-- Transfer a Möbius-direction chart theorem across coordinate reversal `Fin.rev`. -/
theorem exists_mobius_of_rev {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hrev : Consistent5 (polyFn (quadPoly (fun i ↦ r i.rev) (fun k ↦ h (revPair k)))) →
      ∃ κ : K, ∀ k : Fin 120, h (revPair k) = κ * mobiusH (fun i ↦ r i.rev) k) :
    ∃ κ : K, ∀ k : Fin 120, h k = κ * mobiusH r k := by
  have hc' : Consistent5 (polyFn (quadPoly (fun i ↦ r i.rev) (fun k ↦ h (revPair k)))) := by
    rw [polyFn_quadPoly_rev]
    exact consistent5_rev hc
  obtain ⟨κ, hκ⟩ := hrev hc'
  refine ⟨κ, fun k ↦ ?_⟩
  have hk := hκ (revPair k)
  rw [revPair_revPair, mobiusH_rev] at hk
  exact hk

end IntegrableSystems.BHCC.QuadricCert.Torus
