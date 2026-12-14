module

public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusJetBridge
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg2.Chart0
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg2.Chart2

/-!
# All-Degree Torus Degree-2 Möbius Normal Form (`TorusDeg2Mobius`)

Connects our all-degree `consecDefect` jet bridge (`TorusJetBridge`) to the pure-kernel
degree-2 torus charts (`TorusDeg2.Chart0`, `TorusDeg2.Chart2`) + `Fin.rev` symmetry,
proving unconditionally over every field `K` of characteristic zero:

For EVERY `r ∈ (Kˣ)⁴ \ {(-1, -1, -1, -1)}` (i.e., `∃ i, r i ≠ -1`) and EVERY multiaffine
`P` with `eval 0 P = 0`, `∇P(0) = segreGrad r`, and `∀ e face, consecDefect r (homogSqPart 2 P) e face = 0`,
there exists `t : K` such that:
- `homogSqPart 2 P = ∑ k : Fin 120, C (t * mobiusH r k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2)`
- and hence `mobiusTransform (-t) P` satisfies `eval 0 = 0`, `∇(0) = segreGrad r`, and
  `homogSqPart 2 (mobiusTransform (-t) P) = 0`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg2

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Quadratic coordinates `quadCoeffs` and bridge `consecDefect → Q2` -/

/-- The 2-vertex `Finset` of pair `k : Fin 120`. -/
def pairFinset (k : Fin 120) : Finset (Vertex 4) :=
  {vtx (pairOf k).1, vtx (pairOf k).2}

theorem pairFinset_card (k : Fin 120) : (pairFinset k).card = 2 := by
  unfold pairFinset
  exact Finset.card_pair (vtxEquiv.injective.ne (pairOf_ne k))

theorem pairFinset_injective : Function.Injective pairFinset := by
  intro k1 k2 h
  have h1 := pairOf_lt k1
  have h2 := pairOf_lt k2
  have hvtx_inj : Function.Injective vtx := vtxEquiv.injective
  have hmem : ∀ x : Fin 16,
      (x = (pairOf k1).1 ∨ x = (pairOf k1).2) ↔ (x = (pairOf k2).1 ∨ x = (pairOf k2).2) := by
    intro x
    have hx := congrArg (vtx x ∈ ·) h
    simp only [pairFinset, Finset.mem_insert, Finset.mem_singleton, hvtx_inj.eq_iff] at hx
    exact hx.to_iff
  have ha : (pairOf k1).1 = (pairOf k2).1 := by
    have ha1 := (hmem (pairOf k1).1).mp (Or.inl rfl)
    have ha2 := (hmem (pairOf k2).1).mpr (Or.inl rfl)
    apply le_antisymm
    · rcases ha2 with h | h <;> rw [h] <;> omega
    · rcases ha1 with h | h <;> rw [h] <;> omega
  have hb : (pairOf k1).2 = (pairOf k2).2 := by
    have hb1 := (hmem (pairOf k1).2).mp (Or.inr rfl)
    rcases hb1 with hb1 | hb1
    · omega
    · exact hb1
  exact pairOf_injective (Prod.ext ha hb)

/-- Degree-2 coefficients `h k = F.coeff (sqExp (pairFinset k))` of `F`. -/
noncomputable def quadCoeffs {K : Type*} [CommRing K] (F : MvPolynomial (Vertex 4) K) : Fin 120 → K :=
  fun k ↦ F.coeff (sqExp (pairFinset k))

theorem homogSqPart_two_eq_sum_pairs {K : Type*} [CommRing K] (F : MvPolynomial (Vertex 4) K) :
    homogSqPart 2 F =
      ∑ k : Fin 120, C (quadCoeffs F k) * X (vtx (pairOf k).1) * X (vtx (pairOf k).2) := by
  classical
  unfold homogSqPart
  have himg : (Finset.univ : Finset (Fin 120)).image pairFinset =
      (Finset.univ : Finset (Vertex 4)).powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le
    · intro S hS
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, pairFinset_card k⟩
    · rw [Finset.card_image_of_injective _ pairFinset_injective, Finset.card_univ, Fintype.card_fin,
          Finset.card_powersetCard, Finset.card_univ, show Fintype.card (Vertex 4) = 16 by decide]; decide
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ pairFinset_injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold pairFinset quadCoeffs
  have hne : vtx (pairOf k).1 ≠ vtx (pairOf k).2 := vtxEquiv.injective.ne (pairOf_ne k)
  rw [Finset.prod_pair hne, mul_assoc]; rfl

theorem eval_homogSqPart_two {K : Type*} [CommRing K] (F : MvPolynomial (Vertex 4) K)
    (f : Vertex 4 → K) :
    eval f (homogSqPart 2 F) =
      ∑ k : Fin 120, quadCoeffs F k * f (vtx (pairOf k).1) * f (vtx (pairOf k).2) := by
  rw [homogSqPart_two_eq_sum_pairs]
  simp [map_sum, map_mul, eval_C, eval_X]

/-- Relates `Q2 r (quadCoeffs F) e i` to `eval (faceEval (linSolTorus r e) _ _) (homogSqPart 2 F)`. -/
private theorem Q2_eq_faceSum {K : Type*} [CommRing K] (r : Fin 4 → K)
    (F : MvPolynomial (Vertex 4) K) (e : Fin 26 → K) (i : Fin 5) :
    Q2 r (quadCoeffs F) e i =
      -eval (faceEval (linSolTorus r e) i true) (homogSqPart 2 F) +
        ∑ m : Fin 4, r m * eval (faceEval (linSolTorus r e) (i.succAbove m) false) (homogSqPart 2 F) := by
  have hFval : ∀ (j : Fin 5) (b : Bool),
      eval (faceEval (linSolTorus r e) j b) (homogSqPart 2 F) =
        ∑ k : Fin 120, quadCoeffs F k *
          linSolTorus r e (insertBit (pairOf k).1 j b) *
          linSolTorus r e (insertBit (pairOf k).2 j b) := fun j b ↦ by
    rw [eval_homogSqPart_two]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [faceEval, vtxBit_vtx]
  have hlow_eq : ∀ (j : Fin 5),
      eval (faceEval (linSolTorus r e) j false) (homogSqPart 2 F) = -B2 r (quadCoeffs F) e j := by
    intro j; rw [hFval]; unfold B2; rw [neg_neg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : linSolTorus r e (insertBit (pairOf k).1 j false) = z1Val r e 0 (insertBit (pairOf k).1 j false) := by
      unfold linSolTorus z1Val
      have hne31 : insertBit (pairOf k).1 j false ≠ 31 := by
        have : ∀ (v : Fin 16) (j' : Fin 5), insertBit v j' false ≠ 31 := by decide +kernel
        exact this _ _
      cases initIdxOpt (insertBit (pairOf k).1 j false) <;> simp [hne31]
    have h2 : linSolTorus r e (insertBit (pairOf k).2 j false) = z1Val r e 0 (insertBit (pairOf k).2 j false) := by
      unfold linSolTorus z1Val
      have hne31 : insertBit (pairOf k).2 j false ≠ 31 := by
        have : ∀ (v : Fin 16) (j' : Fin 5), insertBit v j' false ≠ 31 := by decide +kernel
        exact this _ _
      cases initIdxOpt (insertBit (pairOf k).2 j false) <;> simp [hne31]
    rw [h1, h2]
  unfold Q2
  rw [hFval i true]
  have hsub : Finset.univ.image lagIdx ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
    intro v hv; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨by revert m; decide, Finset.mem_univ _⟩
  have hpart : -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * z2Val r (quadCoeffs F) e 0 (insertBit v i true)) =
      ∑ m : Fin 4, r m * eval (faceEval (linSolTorus r e) (i.succAbove m) false) (homogSqPart 2 F) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ lagIdx_injective' h), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have ⟨hnone, hne31, hmiss⟩ := lagIdx_not_init' i m
      unfold z2Val
      rw [hnone, ite_eq_right hne31, hmiss, segreGrad_lagIdx, hlow_eq]; ring
    · intro v hv hnot
      have hnl : ∀ m : Fin 4, v ≠ lagIdx m := fun m h ↦
        hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (init_of_ne_lagIdx' i v (Finset.ne_of_mem_erase hv) hnl)
      unfold z2Val; rw [hidx, mul_zero]
  have hpart' : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * z2Val r (quadCoeffs F) e 0 (insertBit v i true)) =
      -(∑ m : Fin 4, r m * eval (faceEval (linSolTorus r e) (i.succAbove m) false) (homogSqPart 2 F)) := by
    linear_combination -hpart
  rw [hpart']; simp only [linSolTorus]; ring

/-- Consecutive defect `consecDefect r (homogSqPart 2 F) e face = 0` implies `Q2 r (quadCoeffs F) e i = Q2 r (quadCoeffs F) e 0`. -/
theorem Q2_sub_zero_eq_zero_of_consecDefect {K : Type*} [CommRing K]
    {r : Fin 4 → K} {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 2 F) e face = 0)
    (e : Fin 26 → K) (i : Fin 5) :
    Q2 r (quadCoeffs F) e i - Q2 r (quadCoeffs F) e 0 = 0 := by
  have hstep : ∀ f : Fin 4, Q2 r (quadCoeffs F) e f.succ = Q2 r (quadCoeffs F) e f.castSucc := by
    intro f
    have hd := hdef e f
    unfold consecDefect at hd
    rw [Q2_eq_faceSum, Q2_eq_faceSum]
    have hsum_diff :
        (∑ m : Fin 4, r m * eval (faceEval (linSolTorus r e) (f.succ.succAbove m) false) (homogSqPart 2 F)) -
        (∑ m : Fin 4, r m * eval (faceEval (linSolTorus r e) (f.castSucc.succAbove m) false) (homogSqPart 2 F)) =
        r f * (eval (faceEval (linSolTorus r e) f.castSucc false) (homogSqPart 2 F) -
               eval (faceEval (linSolTorus r e) f.succ false) (homogSqPart 2 F)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single f]
      · rw [show f.succ.succAbove f = f.castSucc by simp [Fin.succAbove],
            show f.castSucc.succAbove f = f.succ by simp [Fin.succAbove]]; ring
      · intro m _ hne
        have hsame : ∀ (f' m' : Fin 4), m' ≠ f' → f'.succ.succAbove m' = f'.castSucc.succAbove m' := by decide
        rw [hsame f m hne, sub_self]
      · intro h; exact absurd (Finset.mem_univ f) h
    linear_combination hd + hsum_diff
  have h1 : Q2 r (quadCoeffs F) e 1 = Q2 r (quadCoeffs F) e 0 := hstep 0
  have h2 : Q2 r (quadCoeffs F) e 2 = Q2 r (quadCoeffs F) e 0 := (hstep 1).trans h1
  have h3 : Q2 r (quadCoeffs F) e 3 = Q2 r (quadCoeffs F) e 0 := (hstep 2).trans h2
  have h4 : Q2 r (quadCoeffs F) e 4 = Q2 r (quadCoeffs F) e 0 := (hstep 3).trans h3
  fin_cases i <;> simp [h1, h2, h3, h4]

private theorem sum_fin15List' {K : Type*} [AddCommMonoid K] (f : Fin 16 → K) :
    (fin15List.map f).sum = ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, f v := by
  have heq : fin15List = (List.finRange 16).filter (· ≠ 15) := by decide +kernel
  rw [heq, ← List.sum_toFinset _ ((List.nodup_finRange 16).filter _)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp [Finset.mem_erase]

private theorem initIdxOptFast_eq' (w : Fin 32) : initIdxOptFast w = initIdxOpt w := by
  revert w; decide +kernel

private theorem eq_zero_of_izero' {a : ℤ} (h : izero a = true) : a = 0 := by
  unfold izero at h
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => cases h
  | negSucc k => cases h

private theorem eval_L1Fast' {K : Type*} [CommRing K] (rSym : Fin 4 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (L1Fast (gradCache rSym) e j) c =
      L1 (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) j := by
  unfold L1Fast L1 gradCache
  rw [eval_pscale, eval_psum, List.map_map, sum_fin15List']
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [insertBitFast_eq, initIdxOptFast_eq', Vec16.get_ofFn]
  cases initIdxOpt (insertBit v j false) with
  | none => simp
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero' hz]; simp
    · rw [eval_pscale, eval_segreGradSym]; simp [mul_comm]

private theorem eval_z1Fast' {K : Type*} [CommRing K] (rSym : Fin 4 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (t1 : FPoly) (w : Fin 32) :
    FPoly.eval (z1Fast e (Vec5.ofFn (L1Fast (gradCache rSym) e)) t1 w) c =
      z1Val (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) (FPoly.eval t1 c) w := by
  unfold z1Fast z1Val
  rw [initIdxOptFast_eq']
  cases ho : initIdxOpt w with
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero' hz]; simp
    · simp [FPoly.eval]
  | none =>
    dsimp only
    split_ifs with hw
    · rfl
    · rw [Vec5.get_ofFn, missBitFast_eq w hw ho, eval_L1Fast']

private theorem eval_T1Fast0' {K : Type*} [CommRing K] (rSym : Fin 4 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) :
    FPoly.eval (T1Fast0 (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))) c =
      T1 (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) 0 := by
  unfold T1Fast0 T1
  rw [eval_pscale, eval_psum, List.map_map, sum_fin15List']
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [eval_fastPmul, insertBitFast_eq, eval_z1Fast']
  simp [gradCache, Vec16.get_ofFn, eval_segreGradSym]

private theorem sum_lowRefsFast' {K : Type*} [AddCommMonoid K] (i : Fin 5) (f : Fin 16 → Fin 5 → K) :
    ((lowRefsFast i).map fun p ↦ f p.1 p.2).sum =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        match initIdxOpt (insertBit v i true) with
        | some _ => 0
        | none => if insertBit v i true = 31 then 0 else f v (missBit (insertBit v i true)) := by
  have hcheck : ∀ j : Fin 5,
      lowRefsFast j = fin15List.filterMap fun v ↦
        match initIdxOpt (insertBit v j true) with
        | some _ => none
        | none => if insertBit v j true = 31 then none else some (v, missBit (insertBit v j true)) := by
    decide +kernel
  rw [hcheck i, ← sum_fin15List']
  generalize fin15List = l
  induction l with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp [ih]
    | none => split_ifs <;> simp [ih]

private theorem stdGradLit_ok' : ∀ v : Fin 16, pbeq (stdGradLit v) (segreGradSym stdRSym v) = true := by
  decide +kernel

private theorem stdL1Lit_ok' :
    ∀ (a : Fin 26) (j : Fin 5), pbeq (stdL1Lit a j) (L1Fast (gradCache stdRSym) (basisInt a) j) = true := by
  decide +kernel

private theorem stdT1Lit_ok' :
    ∀ a : Fin 26, pbeq (stdT1Lit a)
      (T1Fast0 (gradCache stdRSym) (basisInt a) (Vec5.ofFn (L1Fast (gradCache stdRSym) (basisInt a)))) = true := by
  decide +kernel

private theorem eval_z1StdLit' {K : Type*} [CommRing K] (r : Fin 4 → K)
    (a : Fin 26) (t1Flag : Bool) (w : Fin 32) :
    FPoly.eval (z1StdLit a t1Flag w) (extR r) =
      z1Val r (fun x ↦ (basisInt a x : K))
        (if t1Flag then T1 r (fun x ↦ (basisInt a x : K)) 0 else 0) w := by
  have hrf : (fun m : Fin 4 ↦ FPoly.eval (stdRSym m) (extR r)) = r := funext (eval_stdRSym r)
  have hl1 : ∀ j : Fin 5, FPoly.eval (stdL1Lit a j) (extR r) = L1 r (fun x ↦ (basisInt a x : K)) j := by
    intro j; rw [eq_of_pbeq (stdL1Lit_ok' a j), eval_L1Fast', hrf]
  have ht1 : FPoly.eval (stdT1Lit a) (extR r) = T1 r (fun x ↦ (basisInt a x : K)) 0 := by
    rw [eq_of_pbeq (stdT1Lit_ok' a), eval_T1Fast0', hrf]
  have hinit_case : ∀ x : Fin 32,
      (x.val == (initBitFast a).val) = true ↔ initIdxOpt x = some a := by
    intro x; rw [beq_iff_eq, ← Fin.ext_iff, initBitFast_eq, initIdxOpt_some_iff, eq_comm]
  unfold z1StdLit z1Val
  by_cases hwa : (w.val == (initBitFast a).val) = true
  · simp only [hwa, ite_true, (hinit_case w).mp hwa, basisInt, FPoly.eval, FMono.eval,
      List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_one, Int.cast_one]
  · simp only [hwa, Bool.false_eq_true, ite_false]
    cases ho : initIdxOpt w with
    | some b =>
      have hba : b ≠ a := fun h ↦ hwa ((hinit_case w).mpr (h ▸ ho))
      have hw_lt : w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
        have hall : ∀ (w' : Fin 32) (b' : Fin 26), initIdxOpt w' = some b' →
            w'.val ≠ 31 ∧ w'.val ≠ 30 ∧ w'.val ≠ 29 ∧ w'.val ≠ 27 ∧ w'.val ≠ 23 ∧ w'.val ≠ 15 := by
          decide +kernel
        exact hall w b ho
      rcases hw_lt with ⟨h31, h30, h29, h27, h23, h15⟩
      have hne31 : (w.val == 31) = false := beq_false_of_ne h31
      simp only [hne31, Bool.false_eq_true, ite_false, basisInt, hba, Int.cast_zero]
      rfl
    | none =>
      by_cases hw31 : w = 31
      · subst hw31; simp only [ite_true]; cases t1Flag <;> simp [ht1]
      · have hne31 : (w.val == 31) = false := beq_false_of_ne (fun h ↦ hw31 (Fin.ext h))
        simp only [hne31, Bool.false_eq_true, ite_false, hw31]
        have hw4 : w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
          have hall : ∀ w' : Fin 32, w' ≠ 31 → initIdxOpt w' = none →
              w'.val = 30 ∨ w'.val = 29 ∨ w'.val = 27 ∨ w'.val = 23 ∨ w'.val = 15 := by
            decide +kernel
          exact hall w hw31 ho
        rcases hw4 with h | h | h | h | h
        · have hm : missBit w = 0 := by rw [← missBitFast_eq w hw31 ho]; simp [missBitFast, h]
          simp [h, hm, hl1]
        · have hm : missBit w = 1 := by rw [← missBitFast_eq w hw31 ho]; simp [missBitFast, h]
          simp [h, hm, hl1]
        · have hm : missBit w = 2 := by rw [← missBitFast_eq w hw31 ho]; simp [missBitFast, h]
          simp [h, hm, hl1]
        · have hm : missBit w = 3 := by rw [← missBitFast_eq w hw31 ho]; simp [missBitFast, h]
          simp [h, hm, hl1]
        · have hm : missBit w = 4 := by rw [← missBitFast_eq w hw31 ho]; simp [missBitFast, h]
          simp [h, hm, hl1]

private theorem L1_add' {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (j : Fin 5) :
    L1 r (fun x ↦ e1 x + e2 x) j = L1 r e1 j + L1 r e2 j := by
  unfold L1; rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases initIdxOpt (insertBit v j false) <;> simp [mul_add]

private theorem z1Val_add' {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K)
    (t1 t2 : K) (w : Fin 32) :
    z1Val r (fun x ↦ e1 x + e2 x) (t1 + t2) w = z1Val r e1 t1 w + z1Val r e2 t2 w := by
  unfold z1Val
  cases initIdxOpt w with
  | some a => rfl
  | none =>
    split_ifs
    · rfl
    · exact L1_add' r e1 e2 (missBit w)

private theorem T1_add' {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (i : Fin 5) :
    T1 r (fun x ↦ e1 x + e2 x) i = T1 r e1 i + T1 r e2 i := by
  unfold T1; rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hz := z1Val_add' r e1 e2 0 0 (insertBit v i true); rw [add_zero] at hz; rw [hz, mul_add]

private theorem eval_q2BilinStd' {K : Type*} [CommRing K] (r : Fin 4 → K) (h : Fin 120 → K)
    (a b : Fin 26) (i : Fin 5) :
    ∑ k : Fin 120, FPoly.eval (q2BilinStd a b i (pairOf k).1 (pairOf k).2) (extR r) * h k =
      if a = b then Q2 r h (fun x ↦ (basisInt a x : K)) i
      else Q2 r h (fun x ↦ (basisInt a x : K) + (basisInt b x : K)) i -
           Q2 r h (fun x ↦ (basisInt a x : K)) i -
           Q2 r h (fun x ↦ (basisInt b x : K)) i := by
  have hrf : (fun m : Fin 4 ↦ FPoly.eval (stdRSym m) (extR r)) = r := funext (eval_stdRSym r)
  have hgrad : ∀ v : Fin 16, FPoly.eval (stdGradLit v) (extR r) = segreGrad r v := fun v ↦ by
    rw [eq_of_pbeq (stdGradLit_ok' v), eval_segreGradSym, hrf]
  set ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
  set eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
  have hQ2_expand : ∀ (e : Fin 26 → K),
      Q2 r h e i =
        ∑ k : Fin 120,
          (-(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
             z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) +
           ((lowRefsFast i).map fun p ↦
             segreGrad r p.1 *
               (z1Val r e 0 (insertBit (pairOf k).1 p.2 false) *
                z1Val r e 0 (insertBit (pairOf k).2 p.2 false))).sum) * h k := by
    intro e; simp_rw [add_mul, Finset.sum_add_distrib]; unfold Q2
    have h1 : (∑ k : Fin 120,
        -(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) * h k) =
        -∑ k : Fin 120, h k *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k : Fin 120,
        ((lowRefsFast i).map fun p ↦
          segreGrad r p.1 *
            (z1Val r e 0 (insertBit (pairOf k).1 p.2 false) *
             z1Val r e 0 (insertBit (pairOf k).2 p.2 false))).sum * h k) =
        -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * z2Val r h e 0 (insertBit v i true)) := by
      have hlow_k : ∀ k : Fin 120,
          ((lowRefsFast i).map fun p ↦
            segreGrad r p.1 *
              (z1Val r e 0 (insertBit (pairOf k).1 p.2 false) *
               z1Val r e 0 (insertBit (pairOf k).2 p.2 false))).sum =
          ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            match initIdxOpt (insertBit v i true) with
            | some _ => 0
            | none => if insertBit v i true = 31 then 0 else
                segreGrad r v *
                  (z1Val r e 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                   z1Val r e 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) :=
        fun k ↦ sum_lowRefsFast' i (fun v j ↦ segreGrad r v *
          (z1Val r e 0 (insertBit (pairOf k).1 j false) *
           z1Val r e 0 (insertBit (pairOf k).2 j false)))
      simp_rw [hlow_k, Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; unfold z2Val
      cases initIdxOpt (insertBit v i true) with
      | some _ => simp
      | none =>
        split_ifs
        · simp
        · unfold B2; simp only [mul_neg, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  split_ifs with hab
  · subst hab; rw [hQ2_expand ea]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    unfold q2BilinStd
    simp only [ite_true, eval_padd, eval_pscale, eval_fastPmul, eval_psum, List.map_map,
      insertBitFast_eq, eval_z1StdLit', FMono.eval_nil, Int.cast_neg, Int.cast_one,
      mul_one, neg_one_mul]
    congr 1; congr 1; apply List.map_congr_left; intro p _
    simp [eval_fastPmul, hgrad, eval_z1StdLit', ea]
  · rw [hQ2_expand (fun x ↦ ea x + eb x), hQ2_expand ea, hQ2_expand eb,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff :
        FPoly.eval (q2BilinStd a b i (pairOf k).1 (pairOf k).2) (extR r) =
          (-(z1Val r (fun x ↦ ea x + eb x) (T1 r (fun x ↦ ea x + eb x) 0) (insertBit (pairOf k).1 i true) *
             z1Val r (fun x ↦ ea x + eb x) (T1 r (fun x ↦ ea x + eb x) 0) (insertBit (pairOf k).2 i true)) +
           ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
             (z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).1 p.2 false) *
              z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).2 p.2 false))).sum) -
          (-(z1Val r ea (T1 r ea 0) (insertBit (pairOf k).1 i true) *
             z1Val r ea (T1 r ea 0) (insertBit (pairOf k).2 i true)) +
           ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
             (z1Val r ea 0 (insertBit (pairOf k).1 p.2 false) *
              z1Val r ea 0 (insertBit (pairOf k).2 p.2 false))).sum) -
          (-(z1Val r eb (T1 r eb 0) (insertBit (pairOf k).1 i true) *
             z1Val r eb (T1 r eb 0) (insertBit (pairOf k).2 i true)) +
           ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
             (z1Val r eb 0 (insertBit (pairOf k).1 p.2 false) *
              z1Val r eb 0 (insertBit (pairOf k).2 p.2 false))).sum) := by
      unfold q2BilinStd
      simp only [hab, ite_false, eval_padd, eval_pscale, eval_fastPmul, eval_psum, List.map_map,
        insertBitFast_eq, eval_z1StdLit', FMono.eval_nil, Int.cast_neg, Int.cast_one,
        mul_one, neg_one_mul]
      rw [T1_add', z1Val_add', z1Val_add']
      have hlow_diff : ∀ l : List (Fin 16 × Fin 5),
          (l.map fun p ↦ segreGrad r p.1 *
            (z1Val r ea 0 (insertBit (pairOf k).1 p.2 false) * z1Val r eb 0 (insertBit (pairOf k).2 p.2 false) +
             z1Val r eb 0 (insertBit (pairOf k).1 p.2 false) * z1Val r ea 0 (insertBit (pairOf k).2 p.2 false))).sum =
          (l.map fun p ↦ segreGrad r p.1 *
            (z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).1 p.2 false) *
             z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).2 p.2 false))).sum -
          (l.map fun p ↦ segreGrad r p.1 *
            (z1Val r ea 0 (insertBit (pairOf k).1 p.2 false) *
             z1Val r ea 0 (insertBit (pairOf k).2 p.2 false))).sum -
          (l.map fun p ↦ segreGrad r p.1 *
            (z1Val r eb 0 (insertBit (pairOf k).1 p.2 false) *
             z1Val r eb 0 (insertBit (pairOf k).2 p.2 false))).sum := by
        intro l; induction l with
        | nil => simp
        | cons p rest ih =>
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
          have h1 := z1Val_add' r ea eb 0 0 (insertBit (pairOf k).1 p.2 false)
          have h2 := z1Val_add' r ea eb 0 0 (insertBit (pairOf k).2 p.2 false)
          rw [add_zero] at h1 h2; rw [h1, h2]; ring
      have hmap : ((lowRefsFast i).map ((fun q ↦ FPoly.eval q (extR r)) ∘ fun p ↦
            fastPmul (stdGradLit p.1)
              (padd (fastPmul (z1StdLit a false (insertBit (pairOf k).1 p.2 false))
                              (z1StdLit b false (insertBit (pairOf k).2 p.2 false)))
                    (fastPmul (z1StdLit b false (insertBit (pairOf k).1 p.2 false))
                              (z1StdLit a false (insertBit (pairOf k).2 p.2 false)))))).sum =
          ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
            (z1Val r ea 0 (insertBit (pairOf k).1 p.2 false) * z1Val r eb 0 (insertBit (pairOf k).2 p.2 false) +
             z1Val r eb 0 (insertBit (pairOf k).1 p.2 false) * z1Val r ea 0 (insertBit (pairOf k).2 p.2 false))).sum := by
        congr 1; apply List.map_congr_left; intro p _
        simp [eval_fastPmul, eval_padd, hgrad, eval_z1StdLit', ea, eb]
      rw [hmap, hlow_diff]; simp only [ite_true]; ring
    rw [hcoeff]; ring

/-- Direct soundness of fast `rowsMatchStd` from `consecDefect r (homogSqPart 2 F) e face = 0`! -/
theorem linEval_eq_zero_of_rowsMatchStd_of_consecDefect {K : Type*} [Field K]
    {r : Fin 4 → K} {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 2 F) e face = 0)
    {specs : List (Fin 5 × Fin 26 × Fin 26)} {lits : List LinRow}
    (hm : rowsMatchStd specs lits = true) :
    ∀ lit ∈ lits, linEval (extR r) (extH (quadCoeffs F)) lit = 0 := by
  have hrow : ∀ (face : Fin 5) (a b : Fin 26),
      linEval (extR r) (extH (quadCoeffs F)) (fastBilinRowStd face a b) = 0 := by
    intro face a b
    unfold fastBilinRowStd
    have hfm : ∀ (l : List (Fin 120 × Fin 16 × Fin 16)) (f : Fin 120 × Fin 16 × Fin 16 → FPoly),
        linEval (extR r) (extH (quadCoeffs F))
          (l.filterMap fun p ↦ if fpolyEmpty (f p) then none else some (p.1.val, f p)) =
        (l.map fun p ↦ FPoly.eval (f p) (extR r) * quadCoeffs F p.1).sum := by
      intro l f; induction l with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        split_ifs with he
        · simp [eval_eq_zero_of_fpolyEmpty he (extR r), ih]
        · simp [linEval_cons, extH, ih]
    rw [hfm, sum_pairTriples]
    simp only [eval_padd, eval_pscale, FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    have hsplit : (∑ k : Fin 120,
        (FPoly.eval (q2BilinStd a b face (pairOf k).1 (pairOf k).2) (extR r) +
         -FPoly.eval (q2BilinStd a b 0 (pairOf k).1 (pairOf k).2) (extR r)) * quadCoeffs F k) =
        (∑ k : Fin 120, FPoly.eval (q2BilinStd a b face (pairOf k).1 (pairOf k).2) (extR r) * quadCoeffs F k) -
        (∑ k : Fin 120, FPoly.eval (q2BilinStd a b 0 (pairOf k).1 (pairOf k).2) (extR r) * quadCoeffs F k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, eval_q2BilinStd', eval_q2BilinStd']
    split_ifs
    · exact Q2_sub_zero_eq_zero_of_consecDefect hdef _ face
    · have h1 := Q2_sub_zero_eq_zero_of_consecDefect hdef (fun x ↦ (basisInt a x : K) + (basisInt b x : K)) face
      have h2 := Q2_sub_zero_eq_zero_of_consecDefect hdef (fun x ↦ (basisInt a x : K)) face
      have h3 := Q2_sub_zero_eq_zero_of_consecDefect hdef (fun x ↦ (basisInt b x : K)) face
      linear_combination h1 - h2 - h3
  unfold rowsMatchStd at hm
  rw [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hlen, hall⟩ := hm
  have hgen : ∀ (ss : List (Fin 5 × Fin 26 × Fin 26)) (ls : List LinRow),
      ss.length = ls.length →
      (List.zipWith (fun s lit ↦ linBeq (fastBilinRowStd s.1 s.2.1 s.2.2) lit) ss ls).all id = true →
      ∀ lit ∈ ls, linEval (extR r) (extH (quadCoeffs F)) lit = 0 := by
    intro ss
    induction ss with
    | nil => intro ls hl _ lit hlit; cases ls with | nil => cases hlit | cons _ _ => simp at hl
    | cons s ss ih =>
      intro ls hl ha lit hlit
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at ha
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | hrest
        · rw [← linEval_of_linBeq ha.1]; exact hrow s.1 s.2.1 s.2.2
        · exact ih ls (by simpa using hl) ha.2 lit hrest
  exact hgen specs lits hlen hall

/-! ## 2. Master Chart Reduction & `Fin.rev` Transfer on `(Kˣ)⁴ \ {(-1,-1,-1,-1)}` -/

private theorem exists_mobius_of_chart_consecDefect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (axis : Fin 4)
    (hr : ∀ i : Fin 4, r i ≠ 0) (haxis : r axis + 1 ≠ 0)
    {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 2 F) e face = 0)
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (initLits : List LinRow)
    (steps : List FastStep)
    (targetIdxs : List ℕ)
    (hlen : targetIdxs.length = 120)
    (hmatch : rowsMatchStd rowSpecs initLits = true)
    (hmob : initLits.all (fun row ↦ fpolyEmpty (linDotMobius row)) = true)
    (hslp : fastCheckedSlpOk ([((gaugeIdx axis).val, [(1, [])])] :: initLits)
      (chartGuards axis) steps (unitTargets targetIdxs) = true) :
    ∃ t : K, ∀ k : Fin 120, quadCoeffs F k = t * mobiusH r k := by
  let h := quadCoeffs F
  let t : K := h (gaugeIdx axis) / (r axis + 1)
  let h' : Fin 120 → K := fun k ↦ h k - t * mobiusH r k
  have hgauge : h' (gaugeIdx axis) = 0 := by
    simp only [h', t, mobiusH_gaugeIdx]; field_simp [haxis]; ring
  have hlit_zero := linEval_eq_zero_of_rowsMatchStd_of_consecDefect hdef hmatch
  have hinit : ∀ row ∈ ([((gaugeIdx axis).val, [(1, [])])] :: initLits),
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    simp only [List.mem_cons] at hrow
    rcases hrow with rfl | hmem
    · simp only [linEval_cons, linEval_nil, add_zero, FPoly.eval, FMono.eval,
        List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, mul_one, one_mul, extH, Fin.is_lt, dite_true, hgauge]
    · have hmob_row : fpolyEmpty (linDotMobius row) = true := (List.all_eq_true.mp hmob) row hmem
      rw [linEval_sub_smul, hlit_zero row hmem, linEval_mobius_eq_zero_of_empty r hmob_row, mul_zero, sub_zero]
  have htargets := eval_targets_eq_zero_of_fastCheckedSlpOk hinit (eval_chartGuards_ne_zero hr haxis) hslp
  refine ⟨t, fun k ↦ ?_⟩
  have hmem : (targetIdxs[k.val]'(by omega), [(k.val, [(1, [])])]) ∈ unitTargets targetIdxs := by
    unfold unitTargets; rw [List.mem_iff_getElem]; exact ⟨k.val, by simp [hlen], by simp⟩
  have hzero := htargets _ hmem
  simp only [linEval_cons, linEval_nil, add_zero, FPoly.eval, FMono.eval,
    List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, mul_one, one_mul, extH, Fin.is_lt, dite_true, h'] at hzero
  exact sub_eq_zero.mp hzero

/-- Coordinate-reversal transfer for `exists_mobius` from `consecDefect`. -/
private theorem exists_mobius_of_rev_consecDefect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 2 F) e face = 0)
    (hrev : ∀ F' : MvPolynomial (Vertex 4) K,
      (∀ (e : Fin 26 → K) (face : Fin 4), consecDefect (r ∘ Fin.rev) (homogSqPart 2 F') e face = 0) →
      ∃ t : K, ∀ k : Fin 120, quadCoeffs F' k = t * mobiusH (r ∘ Fin.rev) k) :
    ∃ t : K, ∀ k : Fin 120, quadCoeffs F k = t * mobiusH r k := by
  let eV : Vertex 4 ≃ Vertex 4 := ⟨revV4, revV4, revV4_revV4, revV4_revV4⟩
  let F' : MvPolynomial (Vertex 4) K := MvPolynomial.rename eV F
  have hhom_ren : homogSqPart 2 F' = MvPolynomial.rename eV (homogSqPart 2 F) := by
    classical
    unfold homogSqPart
    rw [map_sum]
    refine Finset.sum_bij (fun S _ ↦ S.map eV.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S1 _ S2 _ h; ext u; have := congrArg (eV u ∈ ·) h; simpa [Finset.mem_map] using this
    · intro T hT; refine ⟨T.map eV.symm.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext u; simp [eV]
    · intro S _; rw [map_mul, rename_C, map_prod]; congr 1
      · have hcoeff : F'.coeff (sqExp S) = F.coeff (sqExp (S.map eV.toEmbedding)) := by
          have hsq_eq : sqExp S = Finsupp.mapDomain eV (sqExp (S.map eV.toEmbedding)) := by
            ext u
            have h1 := Finsupp.mapDomain_apply_of_injective eV.injective (sqExp (S.map eV.toEmbedding)) (eV u)
            rw [show eV (eV u) = u from revV4_revV4 u] at h1
            rw [h1, sqExp_apply, sqExp_apply]; simp [eV]
          rw [hsq_eq, MvPolynomial.coeff_rename_mapDomain _ eV.injective]
        exact congrArg C hcoeff
      · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun u _ ↦ by simp [eV]
  -- Reuse the exact `consecDefect` reversal argument via `TorusDeg4.torus_deg4_of_rev`?
  -- Even simpler: prove `hdef'` directly in 25 lines using `linSolTorus_unique`!
  let rev32 (w : Fin 32) : Fin 32 := vtx5Bit (fun j : Fin 5 ↦ vtx5 w j.rev)
  have hrev32_invol : ∀ w : Fin 32, rev32 (rev32 w) = w := by decide +kernel
  have hrev32_insertBit : ∀ (v : Fin 16) (i : Fin 5) (b : Bool),
      rev32 (insertBit v i b) = insertBit (revBit v) i.rev b := by decide +kernel
  have hrev32_init : ∀ a : Fin 26, (initIdxOpt (rev32 (initBit a))).isSome = true := by decide +kernel
  let revInit (a : Fin 26) : Fin 26 :=
    match initIdxOpt (rev32 (initBit a)) with | some b => b | none => 0
  have hrevInit_spec : ∀ a : Fin 26, initBit (revInit a) = rev32 (initBit a) := fun a ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hrev32_init a)
    have h1 : revInit a = b := by simp [revInit, hb]
    rw [h1, (initIdxOpt_some_iff _ _).mp hb]
  have hseg_comp_rev : ∀ v : Fin 16, segreGrad (r ∘ Fin.rev) v = segreGrad r (revBit v) := fun v ↦ by
    unfold segreGrad
    refine Fintype.prod_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_
    have hv : vtx (revBit v) j.rev = vtx v j := by revert v j; decide +kernel
    simp [hv]
  have hdef' : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect (r ∘ Fin.rev) (homogSqPart 2 F') e face = 0 := by
    intro e face
    let eRev : Fin 26 → K := fun a ↦ e (revInit a)
    have hupper4 : ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v 4 true) = 0 := by
      have hlin_consec : ∀ (x : Fin 32 → K) (f : Fin 4),
          (∑ v : Fin 16, segreGrad r v * x (insertBit v f.castSucc true)) -
          (∑ v : Fin 16, segreGrad r v * x (insertBit v f.succ true)) +
          r f * ((∑ v : Fin 16, segreGrad r v * x (insertBit v f.castSucc false)) -
                 (∑ v : Fin 16, segreGrad r v * x (insertBit v f.succ false))) = 0 := by
        intro x f
        have hrew : ∀ (i : Fin 5) (b : Bool),
            ∑ v : Fin 16, segreGrad r v * x (insertBit v i b) =
              ∑ w : Fin 32, (if vtx5 w i = b then segreGrad r (vtxBit (Fin.removeNth i (vtx5 w))) else 0) * x w := by
          intro i b; symm; simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
          let emb : Fin 16 ↪ Fin 32 := ⟨fun v ↦ insertBit v i b, fun v1 v2 h ↦ by
            have h5 := congrArg vtx5 h
            have hv : ∀ v : Fin 16, Fin.removeNth i (vtx5 (insertBit v i b)) = vtx v := fun v ↦ by rw [vtx_insertBit_eq']; simp
            exact vtxEquiv.injective (show vtx v1 = vtx v2 by rw [← hv v1, ← hv v2, h5])⟩
          have hv5_inv : ∀ w : Fin 32, vtx5Bit (vtx5 w) = w := by decide +kernel
          have hv5_inj : Function.Injective vtx5 := Function.LeftInverse.injective hv5_inv
          have hdom : Finset.univ.filter (fun w : Fin 32 ↦ vtx5 w i = b) = Finset.univ.map emb := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hw; refine ⟨vtxBit (Fin.removeNth i (vtx5 w)), ?_⟩
              apply hv5_inj; change vtx5 (insertBit (vtxBit (Fin.removeNth i (vtx5 w))) i b) = vtx5 w
              rw [vtx_insertBit_eq', vtx_vtxBit]; ext j; by_cases hj : j = i
              · subst hj; simp [hw]
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
            · rintro ⟨v, rfl⟩; change vtx5 (insertBit v i b) i = b; rw [vtx_insertBit_eq']; simp
          rw [hdom, Finset.sum_map]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hv : Fin.removeNth i (vtx5 (insertBit v i b)) = vtx v := by rw [vtx_insertBit_eq']; simp
          change segreGrad r (vtxBit (Fin.removeNth i (vtx5 (insertBit v i b)))) * x (insertBit v i b) =
            segreGrad r v * x (insertBit v i b)
          rw [hv, vtxBit_vtx]
        rw [hrew f.castSucc true, hrew f.succ true, hrew f.castSucc false, hrew f.succ false]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hcoeff : (if vtx5 w f.castSucc = true then segreGrad r (vtxBit (Fin.removeNth f.castSucc (vtx5 w))) else 0) -
            (if vtx5 w f.succ = true then segreGrad r (vtxBit (Fin.removeNth f.succ (vtx5 w))) else 0) +
            r f * ((if vtx5 w f.castSucc = false then segreGrad r (vtxBit (Fin.removeNth f.castSucc (vtx5 w))) else 0) -
                   (if vtx5 w f.succ = false then segreGrad r (vtxBit (Fin.removeNth f.succ (vtx5 w))) else 0)) = 0 := by
          have hseg_rem : ∀ (i : Fin 5), segreGrad r (vtxBit (Fin.removeNth i (vtx5 w))) =
              ∏ j : Fin 4, if vtx5 w (i.succAbove j) = true then 1 else r j := fun i ↦ by
            unfold segreGrad; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [vtx_vtxBit]; rfl
          rw [hseg_rem, hseg_rem]
          have hother : ∀ j : Fin 4, j ≠ f → f.castSucc.succAbove j = f.succ.succAbove j := by revert f; decide
          have hsplit : ∀ (i : Fin 5),
              (∏ j : Fin 4, if vtx5 w (i.succAbove j) = true then (1 : K) else r j) =
              (if vtx5 w (i.succAbove f) = true then 1 else r f) *
              ∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (i.succAbove j) = true then 1 else r j := fun i ↦
            (Finset.mul_prod_erase _ _ (Finset.mem_univ f)).symm
          rw [hsplit f.castSucc, hsplit f.succ]
          have hprod_eq :
              (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (f.castSucc.succAbove j) = true then (1 : K) else r j) =
              (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (f.succ.succAbove j) = true then (1 : K) else r j) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj)]
          rw [hprod_eq, show f.castSucc.succAbove f = f.succ by simp [Fin.succAbove],
              show f.succ.succAbove f = f.castSucc by simp [Fin.succAbove]]
          cases vtx5 w f.castSucc <;> cases vtx5 w f.succ <;> simp <;> ring
        linear_combination x w * hcoeff
      have hst : ∀ f : Fin 4,
          ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v f.castSucc true) =
          ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v f.succ true) := fun f ↦ by
        have hc := hlin_consec (linSolTorus r eRev) f
        rw [linSolTorus_lower_face r eRev f.castSucc, linSolTorus_lower_face r eRev f.succ] at hc
        linear_combination hc
      have h0 := linSolTorus_upper0_face r eRev
      exact (hst 3).symm.trans ((hst 2).symm.trans ((hst 1).symm.trans ((hst 0).symm.trans h0)))
    have hsol_rev : ∀ w : Fin 32, linSolTorus (r ∘ Fin.rev) e w = linSolTorus r eRev (rev32 w) := by
      have huniq := linSolTorus_unique (r := r ∘ Fin.rev) (x := fun w ↦ linSolTorus r eRev (rev32 w))
        (fun j ↦ by
          rw [← linSolTorus_lower_face r eRev j.rev]
          refine Fintype.sum_equiv ⟨revBit, revBit, revBit_revBit, revBit_revBit⟩ _ _ fun v ↦ ?_
          simp only [Equiv.coe_fn_mk, hrev32_insertBit, hseg_comp_rev])
        (by
          rw [← hupper4]
          refine Fintype.sum_equiv ⟨revBit, revBit, revBit_revBit, revBit_revBit⟩ _ _ fun v ↦ ?_
          simp only [Equiv.coe_fn_mk, hrev32_insertBit, hseg_comp_rev]; rfl)
      have he_eq : (fun a ↦ linSolTorus r eRev (rev32 (initBit a))) = e := by
        funext a; rw [← hrevInit_spec a, linSolTorus_init]; simp only [eRev]
        have hinv : revInit (revInit a) = a := by
          apply initBit_injective; rw [hrevInit_spec, hrevInit_spec, hrev32_invol]
        rw [hinv]
      rw [he_eq] at huniq; intro w; exact (congrFun huniq w).symm
    have heval_rev : ∀ (i : Fin 5) (b : Bool),
        eval (faceEval (linSolTorus (r ∘ Fin.rev) e) i b) (homogSqPart 2 F') =
        eval (faceEval (linSolTorus r eRev) i.rev b) (homogSqPart 2 F) := by
      intro i b; rw [hhom_ren, eval_rename]
      refine congrArg (fun fn ↦ eval fn (homogSqPart 2 F)) ?_
      funext v
      simp only [Function.comp_apply, faceEval, eV, Equiv.coe_fn_mk, hsol_rev, hrev32_insertBit]
      have hbit_all : ∀ u : Fin 16, revBit (vtxBit (revV4 (vtx u))) = u := by decide +kernel
      have hbit : revBit (vtxBit (revV4 v)) = vtxBit v := by
        conv_lhs => rw [← vtx_vtxBit v]; exact hbit_all (vtxBit v)
      rw [hbit]
    have h0 := hdef eRev face.rev
    unfold consecDefect at h0 ⊢; dsimp only at h0 ⊢
    rw [heval_rev, heval_rev, heval_rev, heval_rev]
    have hc1 : ∀ f : Fin 4, f.castSucc.rev = f.rev.succ := by decide
    have hc2 : ∀ f : Fin 4, f.succ.rev = f.rev.castSucc := by decide
    rw [hc1 face, hc2 face]; simp only [Function.comp_apply]; linear_combination -h0
  obtain ⟨t, ht⟩ := hrev F' hdef'
  refine ⟨t, fun k ↦ ?_⟩
  -- Transfer `quadCoeffs F' k' = t * mobiusH (r ∘ Fin.rev) k'` back to `k`!
  set u := revBit (pairOf k).1
  set v := revBit (pairOf k).2
  have huv_ne : u ≠ v := fun h ↦ pairOf_ne k (by
    have := congrArg revBit h; simpa [u, v, revBit_revBit] using this)
  let a := min u v
  let b := max u v
  have hab : a < b := lt_of_le_of_ne (min_le_max) (by
    intro heq; rcases le_total u v with h | h
    · exact huv_ne (by simpa [a, b, min_eq_left h, max_eq_right h] using heq)
    · exact huv_ne.symm (by simpa [a, b, min_eq_right h, max_eq_left h] using heq))
  let k' : Fin 120 := pairIdx a b
  have hk'_pair : pairOf k' = (a, b) := pairOf_pairIdx a b hab
  have hset_eq : (pairFinset k').map eV.toEmbedding = pairFinset k := by
    ext x
    simp only [pairFinset, hk'_pair, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, eV, Equiv.toEmbedding_apply, Equiv.coe_fn_mk]
    have hv_rev : ∀ y : Fin 16, revV4 (vtx y) = vtx (revBit y) := fun y ↦ (vtx_revBit y).symm
    rcases le_total u v with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · left; rw [hv_rev, revBit_revBit]
        · right; rw [hv_rev, revBit_revBit]
      · rintro (rfl | rfl)
        · exact ⟨vtx u, Or.inl rfl, by rw [hv_rev, revBit_revBit]⟩
        · exact ⟨vtx v, Or.inr rfl, by rw [hv_rev, revBit_revBit]⟩
    · simp only [a, b, min_eq_right h, max_eq_left h]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · right; rw [hv_rev, revBit_revBit]
        · left; rw [hv_rev, revBit_revBit]
      · rintro (rfl | rfl)
        · exact ⟨vtx u, Or.inr rfl, by rw [hv_rev, revBit_revBit]⟩
        · exact ⟨vtx v, Or.inl rfl, by rw [hv_rev, revBit_revBit]⟩
  have hcoeff_eq : quadCoeffs F' k' = quadCoeffs F k := by
    unfold quadCoeffs
    have hsq : sqExp (pairFinset k') = Finsupp.mapDomain eV (sqExp (pairFinset k)) := by
      rw [← hset_eq]; ext x
      have h1 := Finsupp.mapDomain_apply_of_injective eV.injective (sqExp ((pairFinset k').map eV.toEmbedding)) (eV x)
      rw [show eV (eV x) = x from revV4_revV4 x] at h1
      rw [h1, sqExp_apply, sqExp_apply]; simp [eV]
    rw [hsq]; exact MvPolynomial.coeff_rename_mapDomain eV eV.injective F (sqExp (pairFinset k))
  have hmob_eq : mobiusH (r ∘ Fin.rev) k' = mobiusH r k := by
    unfold mobiusH
    rw [hk'_pair, hseg_comp_rev, hseg_comp_rev]
    rcases le_total u v with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h, u, v, revBit_revBit]
    · simp only [a, b, min_eq_right h, max_eq_left h, u, v, revBit_revBit, add_comm]
  rw [← hcoeff_eq, ht k', hmob_eq]

/-- **All-Degree Torus Degree-2 Möbius Normal Form Theorem:**
For every `r ∈ (Kˣ)⁴` with `∃ i, r i ≠ -1` and every `F` with `∀ e face, consecDefect r (homogSqPart 2 F) e face = 0`,
there exists `t : K` such that `quadCoeffs F k = t * mobiusH r k` for all `k : Fin 120`! -/
theorem torus_deg2_exists_mobius {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hnotAllMinus : ∃ i : Fin 4, r i ≠ -1)
    {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 2 F) e face = 0) :
    ∃ t : K, ∀ k : Fin 120, quadCoeffs F k = t * mobiusH r k := by
  obtain ⟨i, hi⟩ := hnotAllMinus
  have hadd : r i + 1 ≠ 0 := fun h ↦ hi (eq_neg_of_add_eq_zero_left h)
  fin_cases i
  · exact exists_mobius_of_chart_consecDefect 0 hr hadd hdef
      Chart0.rowSpecs Chart0.initLits Chart0.steps Chart0.targetIdxs
      rfl Chart0.init_ok Chart0.mob_ok Chart0.slp_ok
  · refine exists_mobius_of_rev_consecDefect hdef fun F' hdef' ↦ ?_
    exact exists_mobius_of_chart_consecDefect 2 (fun j ↦ hr j.rev) (by simpa [Fin.rev] using hadd) hdef'
      Chart2.rowSpecs Chart2.initLits Chart2.steps Chart2.targetIdxs
      rfl Chart2.init_ok Chart2.mob_ok Chart2.slp_ok
  · exact exists_mobius_of_chart_consecDefect 2 hr hadd hdef
      Chart2.rowSpecs Chart2.initLits Chart2.steps Chart2.targetIdxs
      rfl Chart2.init_ok Chart2.mob_ok Chart2.slp_ok
  · refine exists_mobius_of_rev_consecDefect hdef fun F' hdef' ↦ ?_
    exact exists_mobius_of_chart_consecDefect 0 (fun j ↦ hr j.rev) (by simpa [Fin.rev] using hadd) hdef'
      Chart0.rowSpecs Chart0.initLits Chart0.steps Chart0.targetIdxs
      rfl Chart0.init_ok Chart0.mob_ok Chart0.slp_ok

end IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg2
