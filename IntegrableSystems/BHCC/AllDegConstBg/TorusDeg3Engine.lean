module

public import IntegrableSystems.BHCC.QuadricCert.Torus.FastEngine
public import IntegrableSystems.BHCC.QuadricCert.Torus.AxisRev
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge
public import IntegrableSystems.BHCC.PolynomialSource

/-!
# Pure-kernel cubic-jet torus engine (`TorusDeg3Engine`)

Extends `QuadricCert.Torus.FastEngine` to homogeneous degree-3 multiaffine deformations `D_3(r)`
on the Segre gradient 4-torus `(K^*)^4`:
1. `deg3PolarRow face a b c`: computes the exact polarized coefficient of `z_a z_b z_c` in the
   consecutive-difference cubic defect
     `D_3^consec(r, F; z, face) = F(U_face) - F(U_{face+1}) + r_face * (F(L_face) - F(L_{face+1}))`
   over `ℤ[r₀, r₁, r₂, r₃]`;
2. `linEval_deg3PolarRow_eq_zero`: proves that for any multiaffine `P` with `Consistent5 (polyFn P)`,
   `P(0) = 0`, `∇P(0) = segreGrad r`, and `homogSqPart 2 P = 0`, all polarized cubic rows vanish on
   the 560 cubic coefficients of `P`;
3. Sharded `NodeBank` (depth-9 `RowTrie` shards of 512 nodes each) + stateless parallel `BankStep`
   verification (`checkInitChunk`, `checkStepChunk`) + zero-back-substitution triangular elimination
   soundness (`eq_zero_of_triangularOk`);
4. `torus_deg3_of_rev`: exact coordinate-reversal transfer (`Fin.rev`) reducing `r_3^2 ≠ 1` to
   `r_0^2 ≠ 1` and `r_2^2 ≠ 1` to `r_1^2 ≠ 1`.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Indexing the 560 unordered triples in `Fin 16` -/

/-- All 560 strictly increasing triples `(u, v, w)` in `Fin 16` in lexicographic order. -/
def allTriplesList : List (Fin 16 × Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun u ↦
    (List.finRange 16).flatMap fun v ↦
      if u < v then
        (List.finRange 16).filterMap fun w ↦ if v < w then some (u, v, w) else none
      else []

set_option maxRecDepth 200000 in
theorem allTriplesList_length : allTriplesList.length = 560 := by decide +kernel

/-- Integer key `256*u + 16*v + w` strictly ordering `Fin 16 × Fin 16 × Fin 16`. -/
def tripleKey (t : Fin 16 × Fin 16 × Fin 16) : ℕ :=
  t.1.val * 256 + t.2.1.val * 16 + t.2.2.val

private def tripleChainOk : List (Fin 16 × Fin 16 × Fin 16) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (tripleKey a < tripleKey b) && tripleChainOk (b :: rest)

private def tripleOrderedOk (ls : List (Fin 16 × Fin 16 × Fin 16)) : Bool :=
  ls.all (fun t ↦ decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2)) && tripleChainOk ls

set_option maxRecDepth 200000 in
private theorem allTriplesList_ordered_ok : tripleOrderedOk allTriplesList = true := by
  decide +kernel

/-- O(N) zipped `(Fin 560, triple)` list. -/
def _p_AllDegConstBg_TorusDeg3Engine_zipTriplesAux (idx : ℕ) :
    List (Fin 16 × Fin 16 × Fin 16) → List (Fin 560 × Fin 16 × Fin 16 × Fin 16)
  | [] => []
  | t :: rest =>
    if h : idx < 560 then (⟨idx, h⟩, t) :: _p_AllDegConstBg_TorusDeg3Engine_zipTriplesAux (idx + 1) rest
    else []

/-- Indexed list `(idx, (u, v, w))` of all 560 triples in `Fin 16` (O(560) construction). -/
def tripleEntries : List (Fin 560 × Fin 16 × Fin 16 × Fin 16) :=
  _p_AllDegConstBg_TorusDeg3Engine_zipTriplesAux 0 allTriplesList

/-- The `k`-th strictly increasing triple `(u, v, w)` in `Fin 16`. -/
def tripleOf (k : Fin 560) : Fin 16 × Fin 16 × Fin 16 :=
  allTriplesList[k.val]'(by rw [allTriplesList_length]; exact k.isLt)

theorem tripleOf_lt (k : Fin 560) :
    (tripleOf k).1 < (tripleOf k).2.1 ∧ (tripleOf k).2.1 < (tripleOf k).2.2 := by
  have hall := (Bool.and_eq_true _ _).mp allTriplesList_ordered_ok
  have hmem : tripleOf k ∈ allTriplesList := List.getElem_mem _
  have h1 := (List.all_eq_true.mp hall.1) _ hmem
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h1

private theorem pairwise_lt_of_tripleChainOk :
    ∀ ls : List (Fin 16 × Fin 16 × Fin 16), tripleChainOk ls = true →
      ls.Pairwise (fun a b ↦ tripleKey a < tripleKey b)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [tripleChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_tripleChainOk (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hrest)

theorem tripleOf_injective : Function.Injective tripleOf := by
  have hch := ((Bool.and_eq_true _ _).mp allTriplesList_ordered_ok).2
  have hpw := pairwise_lt_of_tripleChainOk allTriplesList hch
  have hnodup : allTriplesList.Nodup := hpw.imp fun h ↦ fun heq ↦ Nat.lt_irrefl _ (heq ▸ h)
  intro k1 k2 h
  have hlt1 : k1.val < allTriplesList.length := by rw [allTriplesList_length]; exact k1.isLt
  have hlt2 : k2.val < allTriplesList.length := by rw [allTriplesList_length]; exact k2.isLt
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)

theorem sum_tripleEntries {α : Type*} [AddCommMonoid α]
    (f : Fin 560 × Fin 16 × Fin 16 × Fin 16 → α) :
    (tripleEntries.map f).sum = ∑ k : Fin 560, f (k, tripleOf k) := by
  have hzip : ∀ (ls : List (Fin 16 × Fin 16 × Fin 16)) (idx : ℕ) (hlen : idx + ls.length = 560),
      _p_AllDegConstBg_TorusDeg3Engine_zipTriplesAux idx ls =
        (List.finRange ls.length).map fun j ↦
          (⟨idx + j.val, by omega⟩, ls[j.val]'j.isLt) := by
    intro ls
    induction ls with
    | nil => intro idx _; simp [_p_AllDegConstBg_TorusDeg3Engine_zipTriplesAux]
    | cons t rest ih =>
      intro idx hlen
      simp only [List.length_cons] at hlen ⊢
      have hidx : idx < 560 := by omega
      simp only [_p_AllDegConstBg_TorusDeg3Engine_zipTriplesAux, hidx, dite_true, List.finRange_succ, List.map_cons,
        Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
      congr 1
      rw [ih (idx + 1) (by omega), List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, Fin.val_succ, List.getElem_cons_succ]
      congr 1; apply Fin.ext; dsimp; omega
  unfold tripleEntries tripleOf
  rw [hzip allTriplesList 0 (by rw [Nat.zero_add, allTriplesList_length]), List.map_map,
    ← Fin.sum_univ_def]
  refine Fintype.sum_equiv (finCongr allTriplesList_length) _ _ fun k ↦ ?_
  simp only [Function.comp_apply, Nat.zero_add, finCongr_apply, Fin.val_cast]
  rfl

/-- Map `c : Fin 560 → K` to `ℕ → K` (zero outside `< 560`). -/
def extC {K : Type*} [Zero K] (c : Fin 560 → K) : ℕ → K :=
  fun k ↦ if h : k < 560 then c ⟨k, h⟩ else 0

/-- Cubic coefficient vector `c : Fin 560 → K` extracted from `P : MvPolynomial (Vertex 4) K`. -/
noncomputable def cubicCoeffs {K : Type*} [CommRing K] (P : MvPolynomial (Vertex 4) K) :
    Fin 560 → K := fun k ↦
  let t := tripleOf k
  P.coeff (sqExp ({vtx t.1, vtx t.2.1, vtx t.2.2} : Finset (Vertex 4)))

theorem homogSqPart_three_eq_sum_triples {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) :
    homogSqPart 3 P =
      ∑ k : Fin 560,
        C (cubicCoeffs P k) *
          (X (vtx (tripleOf k).1) * X (vtx (tripleOf k).2.1) * X (vtx (tripleOf k).2.2)) := by
  classical
  unfold homogSqPart cubicCoeffs
  let f : Fin 560 → Finset (Vertex 4) := fun k ↦
    let t := tripleOf k
    {vtx t.1, vtx t.2.1, vtx t.2.2}
  have hvtx_inj : Function.Injective vtx := vtxEquiv.injective
  have hf_ne : ∀ k : Fin 560,
      vtx (tripleOf k).1 ≠ vtx (tripleOf k).2.1 ∧
      vtx (tripleOf k).1 ≠ vtx (tripleOf k).2.2 ∧
      vtx (tripleOf k).2.1 ≠ vtx (tripleOf k).2.2 := by
    intro k
    have ⟨h1, h2⟩ := tripleOf_lt k
    exact ⟨fun h ↦ (ne_of_lt h1) (hvtx_inj h),
           fun h ↦ (ne_of_lt (lt_trans h1 h2)) (hvtx_inj h),
           fun h ↦ (ne_of_lt h2) (hvtx_inj h)⟩
  have hf_card : ∀ k : Fin 560, (f k).card = 3 := by
    intro k
    have ⟨h12, h13, h23⟩ := hf_ne k
    dsimp only [f]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hf_mem : ∀ k : Fin 560, f k ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3 := fun k ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf_card k⟩
  have hf_inj : Function.Injective f := by
    intro k1 k2 heq
    have hlt1 := tripleOf_lt k1
    have hlt2 := tripleOf_lt k2
    set t1 := tripleOf k1; set t2 := tripleOf k2
    have hmem : ∀ x : Fin 16, (x = t1.1 ∨ x = t1.2.1 ∨ x = t1.2.2) ↔
        (x = t2.1 ∨ x = t2.2.1 ∨ x = t2.2.2) := by
      intro x
      have h := congrArg (vtx x ∈ ·) heq
      simp only [f, Finset.mem_insert, Finset.mem_singleton, hvtx_inj.eq_iff] at h
      exact h.to_iff
    have ha1 := (hmem t1.1).mp (Or.inl rfl)
    have hb1 := (hmem t1.2.1).mp (Or.inr (Or.inl rfl))
    have hc1 := (hmem t1.2.2).mp (Or.inr (Or.inr rfl))
    have ha2 := (hmem t2.1).mpr (Or.inl rfl)
    have hb2 := (hmem t2.2.1).mpr (Or.inr (Or.inl rfl))
    have hc2 := (hmem t2.2.2).mpr (Or.inr (Or.inr rfl))
    have h1 : t1.1 = t2.1 := by
      apply le_antisymm
      · rcases ha2 with h | h | h
        · exact h.ge
        · exact (lt_of_lt_of_eq hlt1.1 h.symm).le
        · exact (lt_of_lt_of_eq (lt_trans hlt1.1 hlt1.2) h.symm).le
      · rcases ha1 with h | h | h
        · exact h.ge
        · exact (lt_of_lt_of_eq hlt2.1 h.symm).le
        · exact (lt_of_lt_of_eq (lt_trans hlt2.1 hlt2.2) h.symm).le
    have h3 : t1.2.2 = t2.2.2 := by
      apply le_antisymm
      · rcases hc1 with h | h | h
        · exact (lt_of_eq_of_lt h (lt_trans hlt2.1 hlt2.2)).le
        · exact (lt_of_eq_of_lt h hlt2.2).le
        · exact h.le
      · rcases hc2 with h | h | h
        · exact (lt_of_eq_of_lt h (lt_trans hlt1.1 hlt1.2)).le
        · exact (lt_of_eq_of_lt h hlt1.2).le
        · exact h.le
    have h2 : t1.2.1 = t2.2.1 := by
      rcases hb1 with h | h | h
      · exfalso; rw [← h1] at h; exact (ne_of_gt hlt1.1) h
      · exact h
      · exfalso; rw [← h3] at h; exact (ne_of_lt hlt1.2) h
    exact tripleOf_injective (Prod.ext h1 (Prod.ext h2 h3))
  have hcard : (Finset.univ.image f).card = ((Finset.univ : Finset (Vertex 4)).powersetCard 3).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, Finset.card_powersetCard,
      Finset.card_univ]
    have h16 : Fintype.card (Vertex 4) = 16 := by decide
    rw [h16]; decide
  have hbij : (Finset.univ : Finset (Vertex 4)).powersetCard 3 = Finset.univ.image f :=
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS; exact hf_mem k) hcard.ge).symm
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have ⟨h12, h13, h23⟩ := hf_ne k
  dsimp only [f]
  rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_assoc]

/-! ## 2. Exact symbolic polarized cubic defect row `deg3PolarRow` -/

private theorem stdL1Lit_ok' :
    ∀ (a : Fin 26) (j : Fin 5),
      pbeq (stdL1Lit a j) (L1Fast (gradCache stdRSym) (basisInt a) j) = true := by
  decide +kernel

private theorem stdT1Lit_ok' :
    ∀ a : Fin 26, pbeq (stdT1Lit a)
      (T1Fast0 (gradCache stdRSym) (basisInt a)
        (Vec5.ofFn (L1Fast (gradCache stdRSym) (basisInt a)))) = true := by
  decide +kernel

private theorem fin15List_eq :
    fin15List = (List.finRange 15).map (fun v : Fin 15 ↦ (⟨v.val, by omega⟩ : Fin 16)) := by
  decide +kernel

private theorem insertBit_lt15_ne_31 :
    ∀ u : Fin 15, insertBit ⟨u.val, by omega⟩ 0 true ≠ 31 := by
  decide +kernel

private theorem sum_finRange15 {K : Type*} [AddCommMonoid K] (f : Fin 16 → K) :
    ((List.finRange 15).map fun v : Fin 15 ↦ f ⟨v.val, by omega⟩).sum =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, f v := by
  have h1 : ((List.finRange 15).map fun v : Fin 15 ↦ f ⟨v.val, by omega⟩).sum =
      ∑ v : Fin 15, f ⟨v.val, by omega⟩ := by
    rw [Fin.sum_univ_def]
  rw [h1]
  refine Finset.sum_bij (fun (v : Fin 15) _ ↦ (⟨v.val, by omega⟩ : Fin 16)) ?_ ?_ ?_ ?_
  · intro v _; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact ⟨⟨x.val, by have := x.isLt; have : x.val ≠ 15 := fun h ↦ hx (Fin.ext h); omega⟩,
      Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem eval_gradCache_std {K : Type*} [CommRing K] (r : Fin 4 → K) (u : Fin 16) :
    FPoly.eval ((gradCache stdRSym).get u) (extR r) = segreGrad r u := by
  have hrf : (fun m : Fin 4 ↦ FPoly.eval (stdRSym m) (extR r)) = r := funext (eval_stdRSym r)
  simp only [gradCache, Vec16.get_ofFn, eval_segreGradSym, hrf]

private theorem izero_zero : izero 0 = true := rfl

private theorem eval_L1Fast' {K : Type*} [CommRing K] (r : Fin 4 → K) (a : Fin 26) (j : Fin 5) :
    FPoly.eval (stdL1Lit a j) (extR r) = L1 r (fun x ↦ (basisInt a x : K)) j := by
  rw [eq_of_pbeq (stdL1Lit_ok' a j)]
  unfold L1Fast L1
  rw [eval_pscale, eval_psum, List.map_map, fin15List_eq, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  have hsum : (List.finRange 15).map (fun v ↦
      FPoly.eval (match initIdxOptFast (insertBitFast ⟨v.val, by omega⟩ j false) with
        | some idx =>
          if izero (basisInt a idx) = true then []
          else pscale (basisInt a idx, []) ((gradCache stdRSym).get ⟨v.val, by omega⟩)
        | none => []) (extR r)) =
      (List.finRange 15).map (fun v ↦
        segreGrad r ⟨v.val, by omega⟩ *
          match initIdxOpt (insertBit ⟨v.val, by omega⟩ j false) with
          | some idx => (basisInt a idx : K)
          | none => 0) := by
    apply List.map_congr_left; intro v _
    rw [initIdxOptFast_eq, insertBitFast_eq]
    cases initIdxOpt (insertBit ⟨v.val, by omega⟩ j false) with
    | none => simp [FPoly.eval]
    | some idx =>
      dsimp only
      by_cases hz : basisInt a idx = 0
      · rw [hz, izero_zero]; simp [FPoly.eval]
      · have hiz : izero (basisInt a idx) = false := by simp [izero, hz]
        simp only [hiz, Bool.false_eq_true, ite_false]
        rw [eval_pscale, eval_gradCache_std]
        simp only [FMono.eval_nil, mul_one]
        ring
  change ((List.finRange 15).map (fun v ↦
      FPoly.eval (match initIdxOptFast (insertBitFast ⟨v.val, by omega⟩ j false) with
        | some idx =>
          if izero (basisInt a idx) = true then []
          else pscale (basisInt a idx, []) ((gradCache stdRSym).get ⟨v.val, by omega⟩)
        | none => []) (extR r))).sum = _
  rw [hsum]
  exact sum_finRange15 (fun v ↦ segreGrad r v *
    match initIdxOpt (insertBit v j false) with
    | some idx => (basisInt a idx : K)
    | none => 0)

private theorem eval_T1Fast' {K : Type*} [CommRing K] (r : Fin 4 → K) (a : Fin 26) :
    FPoly.eval (stdT1Lit a) (extR r) = T1 r (fun x ↦ (basisInt a x : K)) 0 := by
  rw [eq_of_pbeq (stdT1Lit_ok' a)]
  unfold T1Fast0 T1
  rw [eval_pscale, eval_psum, List.map_map, fin15List_eq, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  let Lvec := Vec5.ofFn (L1Fast (gradCache stdRSym) (basisInt a))
  have hsum : (List.finRange 15).map (fun v ↦
      FPoly.eval (fastPmul ((gradCache stdRSym).get ⟨v.val, by omega⟩)
        (z1Fast (basisInt a) Lvec [] (insertBitFast ⟨v.val, by omega⟩ 0 true))) (extR r)) =
      (List.finRange 15).map (fun v ↦
        segreGrad r ⟨v.val, by omega⟩ *
          z1Val r (fun x ↦ (basisInt a x : K)) 0 (insertBit ⟨v.val, by omega⟩ 0 true)) := by
    apply List.map_congr_left; intro v _
    rw [eval_fastPmul, eval_gradCache_std, insertBitFast_eq]
    congr 1
    unfold z1Fast z1Val
    rw [initIdxOptFast_eq]
    cases ho : initIdxOpt (insertBit ⟨v.val, by omega⟩ 0 true) with
    | some idx =>
      dsimp only
      by_cases hz : basisInt a idx = 0
      · rw [hz, izero_zero]; simp [FPoly.eval]
      · have hiz : izero (basisInt a idx) = false := by simp [izero, hz]
        simp [hiz, FPoly.eval, FMono.eval]
    | none =>
      have hne31 : insertBit ⟨v.val, by omega⟩ 0 true ≠ 31 := insertBit_lt15_ne_31 v
      simp only [hne31, ite_false]
      dsimp only [Lvec]
      rw [Vec5.get_ofFn, ← eq_of_pbeq (stdL1Lit_ok' a _), eval_L1Fast', missBitFast_eq _ hne31 ho]
  change ((List.finRange 15).map (fun v ↦
      FPoly.eval (fastPmul ((gradCache stdRSym).get ⟨v.val, by omega⟩)
        (z1Fast (basisInt a) Lvec [] (insertBitFast ⟨v.val, by omega⟩ 0 true))) (extR r))).sum = _
  rw [hsum]
  exact sum_finRange15 (fun v ↦ segreGrad r v *
    z1Val r (fun x ↦ (basisInt a x : K)) 0 (insertBit v 0 true))

/-- Evaluation of `z1StdLit a true w` equals the linear 5-cube solution for basis vector `e_a`. -/
theorem eval_z1StdLit_true {K : Type*} [CommRing K] (r : Fin 4 → K) (a : Fin 26) (w : Fin 32) :
    FPoly.eval (z1StdLit a true w) (extR r) =
      z1Val r (fun x ↦ (basisInt a x : K)) (T1 r (fun x ↦ (basisInt a x : K)) 0) w := by
  have hinit_case : ∀ x : Fin 32,
      (x.val == (initBitFast a).val) = true ↔ initIdxOpt x = some a := by
    intro x
    rw [beq_iff_eq, ← Fin.ext_iff, initBitFast_eq, initIdxOpt_some_iff, eq_comm]
  unfold z1StdLit z1Val
  by_cases hwa : (w.val == (initBitFast a).val) = true
  · simp only [hwa, ite_true, (hinit_case w).mp hwa, basisInt, FPoly.eval, FMono.eval,
      List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_one, Int.cast_one]
  · simp only [hwa, Bool.false_eq_true, ite_false]
    cases ho : initIdxOpt w with
    | some b =>
      have hba : b ≠ a := fun h ↦ hwa ((hinit_case w).mpr (h ▸ ho))
      have hw_not_w4 : w.val ≠ 31 ∧ (match w.val with
          | 30 => stdL1Lit a 0 | 29 => stdL1Lit a 1 | 27 => stdL1Lit a 2
          | 23 => stdL1Lit a 3 | 15 => stdL1Lit a 4 | _ => []) = [] := by
        have hall : ∀ (a' : Fin 26) (w' : Fin 32) (b' : Fin 26), initIdxOpt w' = some b' →
            w'.val ≠ 31 ∧ (match w'.val with
              | 30 => stdL1Lit a' 0 | 29 => stdL1Lit a' 1 | 27 => stdL1Lit a' 2
              | 23 => stdL1Lit a' 3 | 15 => stdL1Lit a' 4 | _ => []) = [] := by
          decide +kernel
        exact hall a w b ho
      have hne31 : (w.val == 31) = false := beq_false_of_ne hw_not_w4.1
      simp only [hne31, Bool.false_eq_true, ite_false, basisInt, hba, Int.cast_zero]
      change FPoly.eval (match w.val with
        | 30 => stdL1Lit a 0 | 29 => stdL1Lit a 1 | 27 => stdL1Lit a 2
        | 23 => stdL1Lit a 3 | 15 => stdL1Lit a 4 | _ => []) (extR r) = 0
      rw [hw_not_w4.2]; rfl
    | none =>
      by_cases hw31 : w = 31
      · subst hw31; simp [eval_T1Fast']
      · have hne31 : (w.val == 31) = false := beq_false_of_ne (fun h ↦ hw31 (Fin.ext h))
        simp only [hne31, Bool.false_eq_true, ite_false, hw31]
        have hw4 : w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
          have hall : ∀ w' : Fin 32, w' ≠ 31 → initIdxOpt w' = none →
              w'.val = 30 ∨ w'.val = 29 ∨ w'.val = 27 ∨ w'.val = 23 ∨ w'.val = 15 := by
            decide +kernel
          exact hall w hw31 ho
        rcases hw4 with h | h | h | h | h
        · have hm : missBit w = 0 := by have : w = 30 := Fin.ext h; subst this; decide
          rw [h, hm]; exact eval_L1Fast' r a 0
        · have hm : missBit w = 1 := by have : w = 29 := Fin.ext h; subst this; decide
          rw [h, hm]; exact eval_L1Fast' r a 1
        · have hm : missBit w = 2 := by have : w = 27 := Fin.ext h; subst this; decide
          rw [h, hm]; exact eval_L1Fast' r a 2
        · have hm : missBit w = 3 := by have : w = 23 := Fin.ext h; subst this; decide
          rw [h, hm]; exact eval_L1Fast' r a 3
        · have hm : missBit w = 4 := by have : w = 15 := Fin.ext h; subst this; decide
          rw [h, hm]; exact eval_L1Fast' r a 4

/-- Polarized cubic monomial evaluation of `(u, v, w)` on face `(i, side)` for basis triple `(a, b, c)`. -/
def polarFace3 (a b c : Fin 26) (i : Fin 5) (side : Bool) (u v w : Fin 16) : FPoly :=
  let wu := insertBitFast u i side
  let wv := insertBitFast v i side
  let ww := insertBitFast w i side
  let au := z1StdLit a true wu; let av := z1StdLit a true wv; let aw := z1StdLit a true ww
  if a == b then
    if b == c then
      fastPmul (fastPmul au av) aw
    else
      let cu := z1StdLit c true wu; let cv := z1StdLit c true wv; let cw := z1StdLit c true ww
      padd (padd (fastPmul (fastPmul au av) cw) (fastPmul (fastPmul au cv) aw))
           (fastPmul (fastPmul cu av) aw)
  else if b == c then
    let bu := z1StdLit b true wu; let bv := z1StdLit b true wv; let bw := z1StdLit b true ww
    padd (padd (fastPmul (fastPmul au bv) bw) (fastPmul (fastPmul bu av) bw))
         (fastPmul (fastPmul bu bv) aw)
  else
    let bu := z1StdLit b true wu; let bv := z1StdLit b true wv; let bw := z1StdLit b true ww
    let cu := z1StdLit c true wu; let cv := z1StdLit c true wv; let cw := z1StdLit c true ww
    padd (padd (padd (fastPmul (fastPmul au bv) cw) (fastPmul (fastPmul au cv) bw))
               (padd (fastPmul (fastPmul bu av) cw) (fastPmul (fastPmul bu cv) aw)))
         (padd (fastPmul (fastPmul cu av) bw) (fastPmul (fastPmul cu bv) aw))

/-- Consecutive-difference polarized cubic defect entry for `(face, a, b, c)` at triple `(u, v, w)`. -/
def deg3PolarCoeff (face : Fin 4) (a b c : Fin 26) (u v w : Fin 16) : FPoly :=
  let i0 : Fin 5 := face.castSucc
  let i1 : Fin 5 := face.succ
  let uDiff := padd (polarFace3 a b c i0 true u v w)
                    (pscale (-1, []) (polarFace3 a b c i1 true u v w))
  let lDiff := padd (polarFace3 a b c i0 false u v w)
                    (pscale (-1, []) (polarFace3 a b c i1 false u v w))
  padd uDiff (fastPmul (FPoly.var face.val) lDiff)

/-- Exact symbolic polarized cubic defect `LinRow` for `(face, a, b, c)` (`face : Fin 4`, `a ≤ b ≤ c`). -/
def deg3PolarRow (face : Fin 4) (a b c : Fin 26) : LinRow :=
  tripleEntries.filterMap fun p ↦
    let poly := deg3PolarCoeff face a b c p.2.1 p.2.2.1 p.2.2.2
    if fpolyEmpty poly then none else some (p.1.val, poly)

/-! ## 3. Bridge from `Consistent5` to `linEval (extR r) (extC c) (deg3PolarRow face a b c) = 0` -/

/-- Algebraic linear 5-cube solution for any Segre gradient `r : Fin 4 → K` and initial data `e : Fin 26 → K`. -/
def linSolTorus {K : Type*} [CommRing K] (r : Fin 4 → K) (e : Fin 26 → K) (w : Fin 32) : K :=
  z1Val r e (T1 r e 0) w

/-- Consecutive-difference cubic defect `D_3^consec(r, c; e, face)`. -/
def cubicConsecDefect {K : Type*} [CommRing K] (r : Fin 4 → K) (c : Fin 560 → K)
    (e : Fin 26 → K) (face : Fin 4) : K :=
  let x := linSolTorus r e
  let evalF (i : Fin 5) (side : Bool) : K :=
    ∑ k : Fin 560, c k *
      (x (insertBit (tripleOf k).1 i side) *
       x (insertBit (tripleOf k).2.1 i side) *
       x (insertBit (tripleOf k).2.2 i side))
  evalF face.castSucc true - evalF face.succ true +
    r face * (evalF face.castSucc false - evalF face.succ false)

private theorem linSolTorus_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K)
    (w : Fin 32) :
    linSolTorus r (fun x ↦ e1 x + e2 x) w = linSolTorus r e1 w + linSolTorus r e2 w := by
  have hL : ∀ j, L1 r (fun x ↦ e1 x + e2 x) j = L1 r e1 j + L1 r e2 j := fun j ↦ by
    unfold L1; rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases initIdxOpt (insertBit v j false) <;> simp [mul_add]
  have hz : ∀ t1 t2 u, z1Val r (fun x ↦ e1 x + e2 x) (t1 + t2) u =
      z1Val r e1 t1 u + z1Val r e2 t2 u := fun t1 t2 u ↦ by
    unfold z1Val; cases initIdxOpt u with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · exact hL _
  have hT : T1 r (fun x ↦ e1 x + e2 x) 0 = T1 r e1 0 + T1 r e2 0 := by
    unfold T1; rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have := hz 0 0 (insertBit v 0 true); rw [add_zero] at this; rw [this, mul_add]
  unfold linSolTorus; rw [hT]; exact hz _ _ w

private theorem linSolTorus_neg {K : Type*} [CommRing K] (r : Fin 4 → K) (e : Fin 26 → K)
    (w : Fin 32) :
    linSolTorus r (fun x ↦ -e x) w = -linSolTorus r e w := by
  have hL : ∀ j, L1 r (fun x ↦ -e x) j = -L1 r e j := fun j ↦ by
    unfold L1
    rw [neg_neg, ← neg_inj, neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases initIdxOpt (insertBit v j false) <;> simp
  have hz : ∀ t u, z1Val r (fun x ↦ -e x) (-t) u = -z1Val r e t u := fun t u ↦ by
    unfold z1Val; cases initIdxOpt u with
    | some _ => rfl
    | none =>
      split_ifs
      · rfl
      · exact hL _
  have hT : T1 r (fun x ↦ -e x) 0 = -T1 r e 0 := by
    unfold T1; rw [← neg_inj, neg_neg, neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have := hz 0 (insertBit v 0 true); rw [neg_zero] at this; rw [this]; ring
  unfold linSolTorus; rw [hT]; exact hz _ w

private theorem linSolTorus_sub {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K)
    (w : Fin 32) :
    linSolTorus r (fun x ↦ e1 x - e2 x) w = linSolTorus r e1 w - linSolTorus r e2 w := by
  have : (fun x ↦ e1 x - e2 x) = fun x ↦ e1 x + (-e2 x) := funext fun x ↦ sub_eq_add_neg _ _
  rw [this, linSolTorus_add, linSolTorus_neg, sub_eq_add_neg]

private theorem eval_polarFace3_eq {K : Type*} [CommRing K] (r : Fin 4 → K)
    (a b c : Fin 26) (i : Fin 5) (side : Bool) (u v w : Fin 16) :
    let ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
    let eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
    let ec : Fin 26 → K := fun x ↦ (basisInt c x : K)
    let m (e : Fin 26 → K) : K :=
      linSolTorus r e (insertBit u i side) *
      linSolTorus r e (insertBit v i side) *
      linSolTorus r e (insertBit w i side)
    if a = b then
      if b = c then FPoly.eval (polarFace3 a b c i side u v w) (extR r) = m ea
      else 2 * FPoly.eval (polarFace3 a b c i side u v w) (extR r) =
        m (fun x ↦ ea x + ec x) - m (fun x ↦ ea x - ec x) - 2 * m ec
    else if b = c then
      2 * FPoly.eval (polarFace3 a b c i side u v w) (extR r) =
        m (fun x ↦ eb x + ea x) - m (fun x ↦ eb x - ea x) - 2 * m ea
    else
      FPoly.eval (polarFace3 a b c i side u v w) (extR r) =
        m (fun x ↦ ea x + eb x + ec x) - m (fun x ↦ ea x + eb x) -
        m (fun x ↦ ea x + ec x) - m (fun x ↦ eb x + ec x) + m ea + m eb + m ec := by
  intro ea eb ec m
  unfold polarFace3
  dsimp only
  by_cases hab : a = b
  · subst hab
    by_cases hbc : a = c
    · subst hbc
      simp only [beq_self_eq_true, ite_true, eval_fastPmul, insertBitFast_eq, eval_z1StdLit_true]
      rfl
    · have hbcB : (a == c) = false := beq_false_of_ne hbc
      simp only [beq_self_eq_true, ite_true, hbcB, hbc, Bool.false_eq_true, ite_false,
        eval_padd, eval_fastPmul, insertBitFast_eq, eval_z1StdLit_true, m,
        linSolTorus_add, linSolTorus_sub]
      simp only [linSolTorus, ea, ec]
      ring
  · have habB : (a == b) = false := beq_false_of_ne hab
    simp only [habB, hab, Bool.false_eq_true, ite_false]
    by_cases hbc : b = c
    · subst hbc
      simp only [beq_self_eq_true, ite_true, eval_padd, eval_fastPmul,
        insertBitFast_eq, eval_z1StdLit_true, m, linSolTorus_add, linSolTorus_sub]
      simp only [linSolTorus, ea, eb]
      ring
    · have hbcB : (b == c) = false := beq_false_of_ne hbc
      simp only [hbcB, hbc, Bool.false_eq_true, ite_false, eval_padd, eval_fastPmul,
        insertBitFast_eq, eval_z1StdLit_true, m, linSolTorus_add]
      simp only [linSolTorus, ea, eb, ec]
      ring

theorem linEval_deg3PolarRow_eq_zero_of_defect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {c : Fin 560 → K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), cubicConsecDefect r c e face = 0)
    (face : Fin 4) (a b c0 : Fin 26) :
    linEval (extR r) (extC c) (deg3PolarRow face a b c0) = 0 := by
  unfold deg3PolarRow
  have hfm : ∀ (l : List (Fin 560 × Fin 16 × Fin 16 × Fin 16))
      (f : Fin 560 × Fin 16 × Fin 16 × Fin 16 → FPoly),
      linEval (extR r) (extC c)
        (l.filterMap fun p ↦ if fpolyEmpty (f p) then none else some (p.1.val, f p)) =
      (l.map fun p ↦ FPoly.eval (f p) (extR r) * c p.1).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs with he
      · rw [eval_eq_zero_of_fpolyEmpty he, zero_mul, zero_add, ih]
      · simp [linEval_cons, extC, p.1.isLt, ih]
  rw [hfm, sum_tripleEntries]
  have hcoeff : ∀ k : Fin 560,
      FPoly.eval (deg3PolarCoeff face a b c0 (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) =
      FPoly.eval (polarFace3 a b c0 face.castSucc true (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) -
      FPoly.eval (polarFace3 a b c0 face.succ true (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) +
      r face *
        (FPoly.eval (polarFace3 a b c0 face.castSucc false (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) -
         FPoly.eval (polarFace3 a b c0 face.succ false (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r)) := by
    intro k
    unfold deg3PolarCoeff
    simp only [eval_padd, eval_pscale, eval_fastPmul, FMono.eval_nil, Int.cast_neg, Int.cast_one,
      mul_one, neg_one_mul]
    have hrv : FPoly.eval (FPoly.var face.val) (extR r) = r face := eval_stdRSym r face
    rw [hrv]; ring
  simp_rw [hcoeff]
  let ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
  let eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
  let ec : Fin 26 → K := fun x ↦ (basisInt c0 x : K)
  have hface_sum : ∀ (i : Fin 5) (side : Bool),
      if a = b then
        if b = c0 then
          ∑ k : Fin 560, FPoly.eval (polarFace3 a b c0 i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) * c k =
            ∑ k : Fin 560, c k * (linSolTorus r ea (insertBit (tripleOf k).1 i side) *
              linSolTorus r ea (insertBit (tripleOf k).2.1 i side) *
              linSolTorus r ea (insertBit (tripleOf k).2.2 i side))
        else
          2 * ∑ k : Fin 560, FPoly.eval (polarFace3 a b c0 i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) * c k =
            (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ ea x + ec x) (insertBit (tripleOf k).1 i side) *
              linSolTorus r (fun x ↦ ea x + ec x) (insertBit (tripleOf k).2.1 i side) *
              linSolTorus r (fun x ↦ ea x + ec x) (insertBit (tripleOf k).2.2 i side))) -
            (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ ea x - ec x) (insertBit (tripleOf k).1 i side) *
              linSolTorus r (fun x ↦ ea x - ec x) (insertBit (tripleOf k).2.1 i side) *
              linSolTorus r (fun x ↦ ea x - ec x) (insertBit (tripleOf k).2.2 i side))) -
            2 * (∑ k : Fin 560, c k * (linSolTorus r ec (insertBit (tripleOf k).1 i side) *
              linSolTorus r ec (insertBit (tripleOf k).2.1 i side) *
              linSolTorus r ec (insertBit (tripleOf k).2.2 i side)))
      else if b = c0 then
        2 * ∑ k : Fin 560, FPoly.eval (polarFace3 a b c0 i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) * c k =
          (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ eb x + ea x) (insertBit (tripleOf k).1 i side) *
            linSolTorus r (fun x ↦ eb x + ea x) (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r (fun x ↦ eb x + ea x) (insertBit (tripleOf k).2.2 i side))) -
          (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ eb x - ea x) (insertBit (tripleOf k).1 i side) *
            linSolTorus r (fun x ↦ eb x - ea x) (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r (fun x ↦ eb x - ea x) (insertBit (tripleOf k).2.2 i side))) -
          2 * (∑ k : Fin 560, c k * (linSolTorus r ea (insertBit (tripleOf k).1 i side) *
            linSolTorus r ea (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r ea (insertBit (tripleOf k).2.2 i side)))
      else
        ∑ k : Fin 560, FPoly.eval (polarFace3 a b c0 i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2) (extR r) * c k =
          (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ ea x + eb x + ec x) (insertBit (tripleOf k).1 i side) *
            linSolTorus r (fun x ↦ ea x + eb x + ec x) (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r (fun x ↦ ea x + eb x + ec x) (insertBit (tripleOf k).2.2 i side))) -
          (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ ea x + eb x) (insertBit (tripleOf k).1 i side) *
            linSolTorus r (fun x ↦ ea x + eb x) (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r (fun x ↦ ea x + eb x) (insertBit (tripleOf k).2.2 i side))) -
          (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ ea x + ec x) (insertBit (tripleOf k).1 i side) *
            linSolTorus r (fun x ↦ ea x + ec x) (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r (fun x ↦ ea x + ec x) (insertBit (tripleOf k).2.2 i side))) -
          (∑ k : Fin 560, c k * (linSolTorus r (fun x ↦ eb x + ec x) (insertBit (tripleOf k).1 i side) *
            linSolTorus r (fun x ↦ eb x + ec x) (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r (fun x ↦ eb x + ec x) (insertBit (tripleOf k).2.2 i side))) +
          (∑ k : Fin 560, c k * (linSolTorus r ea (insertBit (tripleOf k).1 i side) *
            linSolTorus r ea (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r ea (insertBit (tripleOf k).2.2 i side))) +
          (∑ k : Fin 560, c k * (linSolTorus r eb (insertBit (tripleOf k).1 i side) *
            linSolTorus r eb (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r eb (insertBit (tripleOf k).2.2 i side))) +
          (∑ k : Fin 560, c k * (linSolTorus r ec (insertBit (tripleOf k).1 i side) *
            linSolTorus r ec (insertBit (tripleOf k).2.1 i side) *
            linSolTorus r ec (insertBit (tripleOf k).2.2 i side))) := by
    intro i side
    by_cases hab : a = b
    · subst hab
      by_cases hbc : a = c0
      · subst hbc
        simp only [ite_true]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := eval_polarFace3_eq r a a a i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2
        simp only [ite_true] at hk
        rw [hk]; ring
      · simp only [ite_true, hbc, ite_false, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := eval_polarFace3_eq r a a c0 i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2
        simp only [ite_true, hbc, ite_false] at hk
        linear_combination c k * hk
    · simp only [hab, ite_false]
      by_cases hbc : b = c0
      · subst hbc
        simp only [ite_true, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := eval_polarFace3_eq r a b b i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2
        simp only [hab, ite_true, ite_false] at hk
        linear_combination c k * hk
      · simp only [hbc, ite_false, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := eval_polarFace3_eq r a b c0 i side (tripleOf k).1 (tripleOf k).2.1 (tripleOf k).2.2
        simp only [hab, hbc, ite_false] at hk
        linear_combination c k * hk
  -- Combine the four faces `(face.castSucc, true/false)` and `(face.succ, true/false)`.
  have hsplit : ∀ (f1 f2 f3 f4 : Fin 560 → K),
      (∑ k : Fin 560, (f1 k - f2 k + r face * (f3 k - f4 k)) * c k) =
      (∑ k : Fin 560, f1 k * c k) - (∑ k : Fin 560, f2 k * c k) +
        r face * ((∑ k : Fin 560, f3 k * c k) - (∑ k : Fin 560, f4 k * c k)) := by
    intro f1 f2 f3 f4
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  by_cases hab : a = b
  · subst hab
    by_cases hbc : a = c0
    · subst hbc
      have h1 := hface_sum face.castSucc true; simp only [ite_true] at h1
      have h2 := hface_sum face.succ true; simp only [ite_true] at h2
      have h3 := hface_sum face.castSucc false; simp only [ite_true] at h3
      have h4 := hface_sum face.succ false; simp only [ite_true] at h4
      rw [h1, h2, h3, h4]
      exact hdef ea face
    · apply (mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0))
      rw [mul_zero]
      have h1 := hface_sum face.castSucc true; simp only [ite_true, hbc, ite_false] at h1
      have h2 := hface_sum face.succ true; simp only [ite_true, hbc, ite_false] at h2
      have h3 := hface_sum face.castSucc false; simp only [ite_true, hbc, ite_false] at h3
      have h4 := hface_sum face.succ false; simp only [ite_true, hbc, ite_false] at h4
      have hd1 := hdef (fun x ↦ ea x + ec x) face
      have hd2 := hdef (fun x ↦ ea x - ec x) face
      have hd3 := hdef ec face
      unfold cubicConsecDefect at hd1 hd2 hd3
      linear_combination h1 - h2 + r face * (h3 - h4) + hd1 - hd2 - 2 * hd3
  · by_cases hbc : b = c0
    · subst hbc
      apply (mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0))
      rw [mul_zero]
      have h1 := hface_sum face.castSucc true; simp only [hab, ite_true, ite_false] at h1
      have h2 := hface_sum face.succ true; simp only [hab, ite_true, ite_false] at h2
      have h3 := hface_sum face.castSucc false; simp only [hab, ite_true, ite_false] at h3
      have h4 := hface_sum face.succ false; simp only [hab, ite_true, ite_false] at h4
      have hd1 := hdef (fun x ↦ eb x + ea x) face
      have hd2 := hdef (fun x ↦ eb x - ea x) face
      have hd3 := hdef ea face
      unfold cubicConsecDefect at hd1 hd2 hd3
      linear_combination h1 - h2 + r face * (h3 - h4) + hd1 - hd2 - 2 * hd3
    · have h1 := hface_sum face.castSucc true; simp only [hab, hbc, ite_false] at h1
      have h2 := hface_sum face.succ true; simp only [hab, hbc, ite_false] at h2
      have h3 := hface_sum face.castSucc false; simp only [hab, hbc, ite_false] at h3
      have h4 := hface_sum face.succ false; simp only [hab, hbc, ite_false] at h4
      rw [h1, h2, h3, h4]
      have hd1 := hdef (fun x ↦ ea x + eb x + ec x) face
      have hd2 := hdef (fun x ↦ ea x + eb x) face
      have hd3 := hdef (fun x ↦ ea x + ec x) face
      have hd4 := hdef (fun x ↦ eb x + ec x) face
      have hd5 := hdef ea face
      have hd6 := hdef eb face
      have hd7 := hdef ec face
      unfold cubicConsecDefect at hd1 hd2 hd3 hd4 hd5 hd6 hd7
      linear_combination hd1 - hd2 - hd3 - hd4 + hd5 + hd6 + hd7

/-! ### Formal-jet bridge from `Consistent5` to `cubicConsecDefect r (cubicCoeffs P) e face = 0` -/

private theorem segreGrad_top' {K : Type*} [CommRing K] (r : Fin 4 → K) :
    segreGrad r 15 = 1 := segreGrad_top r

private theorem vtx_insertBit_eq (v : Fin 16) (i : Fin 5) (b : Bool) :
    vtx5 (insertBit v i b) = Fin.insertNth (α := fun _ ↦ Bool) i b (vtx v) := by
  have hall : ∀ (v : Fin 16) (i : Fin 5) (b : Bool) (j : Fin 5),
      vtx5 (insertBit v i b) j = Fin.insertNth (α := fun _ ↦ Bool) i b (vtx v) j := by decide +kernel
  funext j; exact hall v i b j

private theorem weight_vtx5_lt_four_iff (w : Fin 32) :
    weight (vtx5 w) < 4 ↔ (initIdxOpt w).isSome = true := by
  revert w; decide +kernel

private theorem vtx5_top : vtx5 31 = (fun _ ↦ true : Vertex 5) := by
  funext j; revert j; decide

private theorem vtx_top : vtx 15 = top4V := by
  funext j; revert j; decide

private theorem initBit_vtx5 (a : Fin 26) : weight (vtx5 (initBit a)) < 4 := by
  revert a; decide +kernel

private theorem segreGrad_miss (r : Fin 4 → K) [CommRing K] (k : Fin 4) :
    segreGrad r (lagIdx k) = r k := segreGrad_lagIdx r k

private theorem insertBit_lagIdx_eq (k : Fin 4) :
    insertBit (lagIdx k) k.castSucc true = insertBit 15 k.succ false ∧
    insertBit (lagIdx k) k.succ true = insertBit 15 k.castSucc false := by
  revert k; decide +kernel

private theorem insertBit_lagIdx_other {k m : Fin 4} (hmk : m ≠ k) :
    insertBit (lagIdx m) k.castSucc true = insertBit (lagIdx m) k.succ true := by
  revert k m hmk; decide +kernel

private theorem w4_eq_insertBit_top (w : Fin 32) (hw : initIdxOpt w = none) (hne : w ≠ 31) :
    w = insertBit 15 (missBit w) false := by
  revert w hw hne; decide +kernel

private theorem w4_upper_eq_lagIdx (i : Fin 5) (v : Fin 16) (hv : v ≠ 15)
    (hw : initIdxOpt (insertBit v i true) = none) :
    ∃ m : Fin 4, v = lagIdx m ∧ missBit (insertBit v i true) = i.succAbove m := by
  revert i v hv hw; decide +kernel

private theorem lagIdx_not_init (i : Fin 5) (m : Fin 4) :
    initIdxOpt (insertBit (lagIdx m) i true) = none ∧
    insertBit (lagIdx m) i true ≠ 31 ∧
    missBit (insertBit (lagIdx m) i true) = i.succAbove m := by
  revert i m; decide +kernel

private theorem lagIdx_injective : Function.Injective lagIdx := by
  intro a b h; revert a b h; decide

private theorem init_of_ne_lagIdx (i : Fin 5) (v : Fin 16) (hv : v ≠ 15)
    (hnl : ∀ m : Fin 4, v ≠ lagIdx m) : (initIdxOpt (insertBit v i true)).isSome = true := by
  revert i v hv hnl; decide +kernel

private theorem lower_of_ne_top (j : Fin 5) (v : Fin 16) (hv : v ≠ 15) :
    (initIdxOpt (insertBit v j false)).isSome = true := by
  revert j v hv; decide +kernel

private theorem insertBit_top_true (i : Fin 5) : insertBit 15 i true = 31 := by
  revert i; decide +kernel

private theorem eval_homogSqPart_three_eq {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (homogSqPart 3 P) =
      ∑ k : Fin 560, cubicCoeffs P k *
        (f (vtx (tripleOf k).1) * f (vtx (tripleOf k).2.1) * f (vtx (tripleOf k).2.2)) := by
  rw [homogSqPart_three_eq_sum_triples]
  simp only [map_sum, map_mul, eval_C, eval_X]

/-- **Formal-jet bridge on the 4-torus:**
For any multiaffine `P` with `Consistent5 (polyFn P)`, `P(0) = 0`, `∇P(0) = segreGrad r`, and
`homogSqPart 2 P = 0`, the consecutive-difference cubic defect vanishes for every initial vector
`e : Fin 26 → K` and every `face : Fin 4`. -/
theorem cubicConsecDefect_eq_zero_of_consistent5 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K}
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0)
    (e : Fin 26 → K) (face : Fin 4) :
    cubicConsecDefect r (cubicCoeffs P) e face = 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hg top4V]
    have htb : vtxBit top4V = 15 := by rw [← vtx_top, vtxBit_vtx]
    rw [htb, segreGrad_top]
    exact one_ne_zero
  -- Build initial power series `a v = C (e_v) * X`
  let a : InitialData 4 (PowerSeries K) := fun u ↦
    PowerSeries.C (match initIdxOpt (vtx5Bit u.val) with | some idx => e idx | none => 0) * PowerSeries.X
  have ha : ∀ u, PowerSeries.constantCoeff (a u) = 0 := fun u ↦ by simp [a]
  obtain ⟨x, hx_init, hx_const, hx_face⟩ := PolynomialSource.exists_series_completion hP hc h0 hreg a ha
  -- Helper: extract coefficient `n` of face equation `eval₂ C (face x) P = 0`
  have hgrad_coeff : ∀ v : Vertex 4, P.coeff (sqExp {v}) = segreGrad r (vtxBit v) := fun v ↦ by
    rw [← eval_zero_pderiv_eq_coeff_single, hg v]
  have hc0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero, h0]
  have hhom1 : homogSqPart 1 P = ∑ v : Vertex 4, C (segreGrad r (vtxBit v)) * X v := by
    rw [homogSqPart_one_deg]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hg v]
  have hhom0 : homogSqPart 0 P = 0 := by rw [homogSqPart_zero_deg, h0, map_zero]
  have hface_coeff : ∀ (n : ℕ) (i : Fin 5) (b : Bool),
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P) = 0 :=
    fun n i b ↦ by rw [hx_face i b, map_zero]
  -- For any `m`, `coeff n (eval₂ C f (homogSqPart d P)) = 0` whenever `d > n` (since `constantCoeff (f v) = 0`).
  have hcard16 : Fintype.card (Vertex 4) = 16 := by decide
  have hcoeff_homog_gt : ∀ (d n : ℕ) (f : Vertex 4 → PowerSeries K),
      (∀ v, PowerSeries.constantCoeff (f v) = 0) → n < d →
      PowerSeries.coeff n (eval₂ PowerSeries.C f (homogSqPart d P)) = 0 := by
    intro d n f hf hnd
    unfold homogSqPart
    rw [eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul]
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hprod0 : PowerSeries.coeff n (eval₂ PowerSeries.C f (∏ v ∈ S, X v)) = 0 := by
      rw [eval₂_prod]
      have hgen : ∀ (T : Finset (Vertex 4)) (m : ℕ), m < T.card →
          PowerSeries.coeff m (∏ v ∈ T, eval₂ PowerSeries.C f (X v)) = 0 := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty => intro m hm; simp at hm
        | @insert v T hv ih =>
          intro m hm
          rw [Finset.prod_insert hv, eval₂_X, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun pq hpq ↦ ?_
          have hpq_sum := Finset.mem_antidiagonal.mp hpq
          rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
          · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hf v, zero_mul]
          · have h2 : pq.2 < T.card := by
              rw [Finset.card_insert_of_notMem hv] at hm; omega
            rw [ih pq.2 h2, mul_zero]
      exact hgen S n (by omega)
    rw [hprod0, mul_zero]
  -- Also `coeff d (eval₂ C f (homogSqPart d P)) = eval (fun v ↦ coeff 1 (f v)) (homogSqPart d P)`.
  have hcoeff_homog_eq : ∀ (d : ℕ) (f : Vertex 4 → PowerSeries K),
      (∀ v, PowerSeries.constantCoeff (f v) = 0) →
      PowerSeries.coeff d (eval₂ PowerSeries.C f (homogSqPart d P)) =
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogSqPart d P) := by
    intro d f hf
    unfold homogSqPart
    rw [eval₂_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul, map_mul, eval_C]
    congr 1
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [eval₂_prod]
    conv_rhs => rw [map_prod]
    have hgen : ∀ (T : Finset (Vertex 4)),
        PowerSeries.coeff T.card (∏ v ∈ T, eval₂ PowerSeries.C f (X v)) =
          ∏ v ∈ T, eval (fun u ↦ PowerSeries.coeff 1 (f u)) (X v) := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert v T hv ih =>
        rw [Finset.card_insert_of_notMem hv, Finset.prod_insert hv, Finset.prod_insert hv,
          eval₂_X, eval_X, PowerSeries.coeff_mul]
        rw [Finset.sum_eq_single (1, T.card)]
        · rw [ih]
        · intro pq hpq hne
          have hsum := Finset.mem_antidiagonal.mp hpq
          rcases Nat.eq_zero_or_pos pq.1 with h0' | hpos
          · rw [h0', PowerSeries.coeff_zero_eq_constantCoeff, hf v, zero_mul]
          · have hgt : pq.1 ≥ 2 := by
              by_contra hlt; have : pq.1 = 1 := by omega
              exact hne (Prod.ext this (by omega))
            have hltT : pq.2 < T.card := by omega
            have hprod0 : PowerSeries.coeff pq.2 (∏ u ∈ T, eval₂ PowerSeries.C f (X u)) = 0 := by
              have hgen2 : ∀ (U : Finset (Vertex 4)) (m : ℕ), m < U.card →
                  PowerSeries.coeff m (∏ u ∈ U, eval₂ PowerSeries.C f (X u)) = 0 := by
                intro U; induction U using Finset.induction_on with
                | empty => intro m hm; simp at hm
                | @insert u U hu ihu =>
                  intro m hm
                  rw [Finset.prod_insert hu, eval₂_X, PowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun ab hab ↦ ?_
                  have hsum2 := Finset.mem_antidiagonal.mp hab
                  rcases Nat.eq_zero_or_pos ab.1 with h1 | h1
                  · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hf u, zero_mul]
                  · rw [Finset.card_insert_of_notMem hu] at hm
                    rw [ihu ab.2 (by omega), mul_zero]
              exact hgen2 T pq.2 hltT
            rw [hprod0, mul_zero]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
    rw [← hcard]; exact hgen S
  -- Step 1: Identify `x_1 (vtx5 w) = linSolTorus r e w`
  let x1 : Fin 32 → K := fun w ↦ PowerSeries.coeff 1 (x (vtx5 w))
  have hx1_init : ∀ u : Fin 26, x1 (initBit u) = e u := by
    intro u
    have hu : weight (vtx5 (initBit u)) < 4 := initBit_vtx5 u
    have hi := hx_init ⟨vtx5 (initBit u), hu⟩
    dsimp only [x1]
    rw [hi]
    have hbit : vtx5Bit (vtx5 (initBit u)) = initBit u := vtx5Bit_vtx5 _
    have hopt : initIdxOpt (initBit u) = some u := (initIdxOpt_some_iff _ _).mpr rfl
    simp [a, hbit, hopt]
  have hx1_face : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad r v * x1 (insertBit v i b) = 0 := by
    intro i b
    have h1 := hface_coeff 1 i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at h1
    rw [Finset.sum_eq_single 1] at h1
    · rw [hhom1, eval₂_sum, map_sum] at h1
      simp only [eval₂_mul, eval₂_C, eval₂_X, PowerSeries.coeff_C_mul] at h1
      have heq := Fintype.sum_equiv vtxEquiv
        (fun v : Fin 16 ↦ segreGrad r v * x1 (insertBit v i b))
        (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * PowerSeries.coeff 1 (x (Fin.insertNth i b v)))
        (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, x1, vtx_insertBit_eq])
      rw [heq]; exact h1
    · intro d hd hne
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · rw [hhom0, eval₂_zero, map_zero]
      · exact hcoeff_homog_gt d 1 _ (fun v ↦ hx_const _) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hx1_eq : ∀ w : Fin 32, x1 w = linSolTorus r e w := by
    have hlow : ∀ j : Fin 5, x1 (insertBit 15 j false) = L1 r e j := by
      intro j
      have hf := hx1_face j false
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
      have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x1 (insertBit v j false) =
          -L1 r e j := by
        rw [L1, neg_neg]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hsome := lower_of_ne_top j v (Finset.ne_of_mem_erase hv)
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hsome
        have hbit := (initIdxOpt_some_iff _ _).mp hidx
        rw [hidx, ← hbit, hx1_init idx]
      rw [hrest] at hf
      linear_combination hf
    have hnot31 : ∀ w : Fin 32, w ≠ 31 → x1 w = z1Val r e 0 w := by
      intro w hne
      unfold z1Val
      cases ho : initIdxOpt w with
      | some idx =>
        have hbit := (initIdxOpt_some_iff _ _).mp ho
        rw [← hbit, hx1_init idx]
      | none =>
        simp only [hne, ite_false]
        conv_lhs => rw [w4_eq_insertBit_top w ho hne]
        exact hlow (missBit w)
    have htop : x1 31 = T1 r e 0 := by
      have hf := hx1_face 0 true
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
        insertBit_top_true] at hf
      unfold T1
      have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x1 (insertBit v 0 true) =
          ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * z1Val r e 0 (insertBit v 0 true) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hne : insertBit v 0 true ≠ 31 := fun h ↦ by
          have := congrArg vtx5 h; rw [vtx_insertBit_eq, vtx5_top] at this
          apply Finset.ne_of_mem_erase hv
          apply vtxEquiv.injective; change vtx v = vtx 15; rw [vtx_top]
          funext m; have := congrFun this ((0 : Fin 5).succAbove m)
          simpa [top4V] using this
        rw [hnot31 _ hne]
      rw [hrest] at hf
      linear_combination hf
    intro w
    by_cases hw : w = 31
    · subst hw; simp [linSolTorus, z1Val, htop, show initIdxOpt 31 = none by decide]
    · unfold linSolTorus z1Val
      have h := hnot31 w hw
      unfold z1Val at h
      simpa [hw] using h
  -- Step 2: `x_2 = 0` since `homogSqPart 2 P = 0`
  let x2 : Fin 32 → K := fun w ↦ PowerSeries.coeff 2 (x (vtx5 w))
  have hx2_init : ∀ u : Fin 26, x2 (initBit u) = 0 := by
    intro u
    have hu : weight (vtx5 (initBit u)) < 4 := initBit_vtx5 u
    have hi := hx_init ⟨vtx5 (initBit u), hu⟩
    dsimp only [x2]; rw [hi]; simp [a]
  have hx2_face : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad r v * x2 (insertBit v i b) = 0 := by
    intro i b
    have h2f := hface_coeff 2 i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at h2f
    rw [Finset.sum_eq_single 1] at h2f
    · rw [hhom1, eval₂_sum, map_sum] at h2f
      simp only [eval₂_mul, eval₂_C, eval₂_X, PowerSeries.coeff_C_mul] at h2f
      have heq := Fintype.sum_equiv vtxEquiv
        (fun v : Fin 16 ↦ segreGrad r v * x2 (insertBit v i b))
        (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * PowerSeries.coeff 2 (x (Fin.insertNth i b v)))
        (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, x2, vtx_insertBit_eq])
      rw [heq]; exact h2f
    · intro d hd hne
      rcases d with _ | _ | _ | d
      · rw [hhom0, eval₂_zero, map_zero]
      · exact absurd rfl hne
      · rw [h2, eval₂_zero, map_zero]
      · exact hcoeff_homog_gt (d + 3) 2 _ (fun v ↦ hx_const _) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hx2_zero : ∀ w : Fin 32, x2 w = 0 := by
    have hlow : ∀ j : Fin 5, x2 (insertBit 15 j false) = 0 := by
      intro j
      have hf := hx2_face j false
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
      have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x2 (insertBit v j false) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top j v (Finset.ne_of_mem_erase hv))
        rw [← (initIdxOpt_some_iff _ _).mp hidx, hx2_init idx, mul_zero]
      rw [hrest, add_zero] at hf; exact hf
    have hnot31 : ∀ w : Fin 32, w ≠ 31 → x2 w = 0 := by
      intro w hne
      cases ho : initIdxOpt w with
      | some idx => rw [← (initIdxOpt_some_iff _ _).mp ho, hx2_init idx]
      | none => rw [w4_eq_insertBit_top w ho hne, hlow]
    intro w
    by_cases hw : w = 31
    · subst hw
      have hf := hx2_face 0 true
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
        insertBit_top_true] at hf
      have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x2 (insertBit v 0 true) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hne : insertBit v 0 true ≠ 31 := fun h ↦ by
          have := congrArg vtx5 h; rw [vtx_insertBit_eq, vtx5_top] at this
          apply Finset.ne_of_mem_erase hv
          apply vtxEquiv.injective; change vtx v = vtx 15; rw [vtx_top]
          funext m; have := congrFun this ((0 : Fin 5).succAbove m)
          simpa [top4V] using this
        rw [hnot31 _ hne, mul_zero]
      rw [hrest, add_zero] at hf; exact hf
    · exact hnot31 w hw
  -- Step 3: Degree-3 jet equation on all 10 faces!
  let x3 : Fin 32 → K := fun w ↦ PowerSeries.coeff 3 (x (vtx5 w))
  have hx3_init : ∀ u : Fin 26, x3 (initBit u) = 0 := by
    intro u
    have hu : weight (vtx5 (initBit u)) < 4 := initBit_vtx5 u
    have hi := hx_init ⟨vtx5 (initBit u), hu⟩
    dsimp only [x3]; rw [hi]; simp [a]
  let Fval (i : Fin 5) (side : Bool) : K :=
    ∑ k : Fin 560, cubicCoeffs P k *
      (linSolTorus r e (insertBit (tripleOf k).1 i side) *
       linSolTorus r e (insertBit (tripleOf k).2.1 i side) *
       linSolTorus r e (insertBit (tripleOf k).2.2 i side))
  have hx3_face : ∀ (i : Fin 5) (b : Bool),
      (∑ v : Fin 16, segreGrad r v * x3 (insertBit v i b)) + Fval i b = 0 := by
    intro i b
    have h3f := hface_coeff 3 i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at h3f
    have hsum13 : (∑ d ∈ Finset.range 17,
        PowerSeries.coeff 3 (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart d P))) =
      PowerSeries.coeff 3 (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 1 P)) +
      PowerSeries.coeff 3 (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 3 P)) := by
      have h13 : ({1, 3} : Finset ℕ) ⊆ Finset.range 17 := by decide
      rw [← Finset.sum_subset h13]
      · rw [Finset.sum_pair (by decide)]
      · intro d _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases d with _ | _ | _ | _ | d
        · rw [hhom0, eval₂_zero, map_zero]
        · exact absurd rfl hnot.1
        · rw [h2, eval₂_zero, map_zero]
        · exact absurd rfl hnot.2
        · exact hcoeff_homog_gt (d + 4) 3 _ (fun v ↦ hx_const _) (by omega)
    rw [hsum13] at h3f
    have hlin : PowerSeries.coeff 3 (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 1 P)) =
        ∑ v : Fin 16, segreGrad r v * x3 (insertBit v i b) := by
      rw [hhom1, eval₂_sum, map_sum]
      simp only [eval₂_mul, eval₂_C, eval₂_X, PowerSeries.coeff_C_mul]
      symm
      exact Fintype.sum_equiv vtxEquiv
        (fun v : Fin 16 ↦ segreGrad r v * x3 (insertBit v i b))
        (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * PowerSeries.coeff 3 (x (Fin.insertNth i b v)))
        (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, x3, vtx_insertBit_eq])
    have hcub : PowerSeries.coeff 3 (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 3 P)) =
        Fval i b := by
      rw [hcoeff_homog_eq 3 _ (fun v ↦ hx_const _), eval_homogSqPart_three_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have heq1 : ∀ u : Fin 16, PowerSeries.coeff 1 (x (Fin.insertNth i b (vtx u))) =
          linSolTorus r e (insertBit u i b) := fun u ↦ by
        rw [← vtx_insertBit_eq, ← hx1_eq]
      rw [heq1, heq1, heq1]
    rw [hlin, hcub] at h3f
    exact h3f
  -- Lower faces: `x3 (insertBit 15 j false) = -Fval j false`
  have hx3_low : ∀ j : Fin 5, x3 (insertBit 15 j false) = -Fval j false := by
    intro j
    have hf := hx3_face j false
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x3 (insertBit v j false) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top j v (Finset.ne_of_mem_erase hv))
      rw [← (initIdxOpt_some_iff _ _).mp hidx, hx3_init idx, mul_zero]
    rw [hrest, add_zero] at hf
    linear_combination hf
  -- Upper faces: `x3 31 = -Fval i true + ∑ m : Fin 4, r m * Fval (i.succAbove m) false`
  have hx3_up : ∀ i : Fin 5,
      x3 31 = -Fval i true + ∑ m : Fin 4, r m * Fval (i.succAbove m) false := by
    intro i
    have hf := hx3_face i true
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true] at hf
    have hsub : Finset.univ.image lagIdx ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
      intro v hv
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      revert m; decide
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x3 (insertBit v i true) =
        -∑ m : Fin 4, r m * Fval (i.succAbove m) false := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h ↦ lagIdx_injective h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have ⟨hnone, hne31, hmiss⟩ := lagIdx_not_init i m
        rw [w4_eq_insertBit_top _ hnone hne31, hmiss, hx3_low, segreGrad_lagIdx]
        ring
      · intro v hv hnot
        have hnl : ∀ m : Fin 4, v ≠ lagIdx m := fun m h ↦
          hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (init_of_ne_lagIdx i v (Finset.ne_of_mem_erase hv) hnl)
        rw [← (initIdxOpt_some_iff _ _).mp hidx, hx3_init idx, mul_zero]
    rw [hrest] at hf
    linear_combination hf
  -- Subtract `hx3_up face.succ` from `hx3_up face.castSucc`!
  have hup0 := hx3_up face.castSucc
  have hup1 := hx3_up face.succ
  have hdiff := hup0.symm.trans hup1
  have hsum_diff : (∑ m : Fin 4, r m * Fval (face.castSucc.succAbove m) false) -
      (∑ m : Fin 4, r m * Fval (face.succ.succAbove m) false) =
      r face * (Fval face.succ false - Fval face.castSucc false) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single face]
    · have h1 : face.castSucc.succAbove face = face.succ := by simp [Fin.succAbove]
      have h2 : face.succ.succAbove face = face.castSucc := by simp [Fin.succAbove]
      rw [h1, h2]; ring
    · intro m _ hne
      have hsame_all : ∀ (f m' : Fin 4), m' ≠ f → f.succ.succAbove m' = f.castSucc.succAbove m' := by
        decide
      rw [hsame_all face m hne, sub_self]
    · intro h; exact absurd (Finset.mem_univ face) h
  unfold cubicConsecDefect
  change Fval face.castSucc true - Fval face.succ true +
    r face * (Fval face.castSucc false - Fval face.succ false) = 0
  linear_combination -hdiff + hsum_diff

/-- Direct bridge: `Consistent5` + vanishing Hessian implies every polarized cubic row vanishes. -/
theorem linEval_deg3PolarRow_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K}
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0)
    (face : Fin 4) (a b c0 : Fin 26) :
    linEval (extR r) (extC (cubicCoeffs P)) (deg3PolarRow face a b c0) = 0 :=
  linEval_deg3PolarRow_eq_zero_of_defect
    (fun e f ↦ cubicConsecDefect_eq_zero_of_consistent5 hP hc h0 hg h2 e f) face a b c0

/-! ## 4. Sharded stateless `NodeBank` + zero-back-substitution triangular SLP verifier -/

/-- Guard polynomials `[r0, r1, r2, r3, r_axis - 1, r_axis + 1]` on cubic chart `axis`. -/
def deg3Guards (axis : Fin 4) : List FPoly :=
  [FPoly.var 0, FPoly.var 1, FPoly.var 2, FPoly.var 3,
   padd (FPoly.var axis.val) [(-1, [])],
   padd (FPoly.var axis.val) [(1, [])]]

theorem eval_deg3Guards_ne_zero {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) {axis : Fin 4}
    (hne1 : r axis ≠ 1) (hneneg1 : r axis ≠ -1) :
    ∀ g ∈ deg3Guards axis, FPoly.eval g (extR r) ≠ 0 := by
  intro g hg
  simp only [deg3Guards, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 0
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 1
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 2
  · simpa [FPoly.var, FPoly.eval, FMono.eval, extR] using hr 3
  · rw [eval_padd]
    have hv : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
    rw [hv]
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_one, Int.cast_neg, Int.cast_one]
    exact fun h ↦ hne1 (by linear_combination h)
  · rw [eval_padd]
    have hv : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
    rw [hv]
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_one, Int.cast_one]
    exact fun h ↦ hneneg1 (by linear_combination h)

/-- Depth-9 `RowTrie` (holds up to 512 rows per shard). -/
def shardDepth : ℕ := 9

/-- Build a depth-9 `RowTrie` from a list of rows (at most 512). -/
def buildShard (rows : List LinRow) : RowTrie :=
  (RowTrie.ofListAux shardDepth .empty 0 rows).1

/-- Sharded bank of `LinRow`s (`bank.get idx` accesses shard `idx >>> 9`, slot `idx &&& 511`). -/
abbrev NodeBank := List RowTrie

def NodeBank.get (bank : NodeBank) (idx : ℕ) : LinRow :=
  RowTrie.get shardDepth (bank.getD (idx >>> 9) .empty) (idx &&& 511)

/-- A stateless SLP justification step for node `idx` inside a pre-populated `NodeBank`. -/
inductive BankStep where
  | comb (idx : ℕ) (terms : List (ℕ × FPoly))
  | divGuard (idx : ℕ) (prev : ℕ) (gIdx : ℕ)
  | divInt (idx : ℕ) (prev : ℕ) (d : ℤ)

/-- Target node index justified by a `BankStep`. -/
def BankStep.targetIdx : BankStep → ℕ
  | .comb idx _ => idx
  | .divGuard idx _ _ => idx
  | .divInt idx _ _ => idx

/-- Pure-kernel check that one `BankStep` is valid in `bank` and only references indices `< idx`. -/
def checkBankStep (bank : NodeBank) (guards : List FPoly) : BankStep → Bool
  | .comb idx terms =>
    terms.all (fun p ↦ p.1 < idx) &&
      linBeq (linSum 32 (terms.map fun p ↦ linScale p.2 (bank.get p.1))) (bank.get idx)
  | .divGuard idx prev gIdx =>
    let g := guards.getD gIdx []
    (prev < idx) && !fpolyEmpty g &&
      linBeq (linScale g (bank.get idx)) (bank.get prev)
  | .divInt idx prev d =>
    (prev < idx) && !izero d &&
      linBeq (linScale [(d, [])] (bank.get idx)) (bank.get prev)

/-- Pure-kernel check that an init chunk `(idx, (face, a, b, c))` matches `bank.get idx`. -/
def checkInitChunk (bank : NodeBank) (specs : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26)) : Bool :=
  specs.all fun s ↦
    linBeq (deg3PolarRow s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) (bank.get s.1)

/-- Pure-kernel check that a step chunk is valid in `bank`. -/
def checkStepChunk (bank : NodeBank) (guards : List FPoly) (steps : List BankStep) : Bool :=
  steps.all (checkBankStep bank guards)

/-- Build unit polynomial `intC * ∏_i guards[i]^{exps[i]}`. -/
def buildUnitPoly (guards : List FPoly) (intC : ℤ) (exps : List ℕ) : FPoly :=
  let rec powMul (acc g : FPoly) : ℕ → FPoly
    | 0 => acc
    | n + 1 => powMul (fastPmul acc g) g n
  let rec go (acc : FPoly) : List FPoly → List ℕ → FPoly
    | [], _ => acc
    | _, [] => acc
    | g :: gs, e :: es => go (powMul acc g e) gs es
  go [(intC, [])] guards exps

private theorem eval_buildUnitPoly_ne_zero {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {intC : ℤ} (hint : intC ≠ 0) (exps : List ℕ) :
    FPoly.eval (buildUnitPoly guards intC exps) c ≠ 0 := by
  have hpow : ∀ (acc g : FPoly) (e : ℕ),
      FPoly.eval acc c ≠ 0 → FPoly.eval g c ≠ 0 →
      FPoly.eval (buildUnitPoly.powMul acc g e) c ≠ 0 := by
    intro acc g e
    induction e generalizing acc with
    | zero => intro ha _; exact ha
    | succ n ih =>
      intro ha hg
      exact ih (fastPmul acc g) (by rw [eval_fastPmul]; exact mul_ne_zero ha hg) hg
  have hgo : ∀ (gs : List FPoly) (es : List ℕ) (acc : FPoly),
      (∀ g ∈ gs, FPoly.eval g c ≠ 0) → FPoly.eval acc c ≠ 0 →
      FPoly.eval (buildUnitPoly.go acc gs es) c ≠ 0 := by
    intro gs
    induction gs with
    | nil => intro es acc _ ha; cases es <;> exact ha
    | cons g gs ih =>
      intro es acc hgs ha
      cases es with
      | nil => exact ha
      | cons e es =>
        exact ih es _ (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg'))
          (hpow acc g e ha (hgs g (List.mem_cons_self ..)))
  refine hgo guards exps [(intC, [])] hguards ?_
  simp [FPoly.eval, FMono.eval, hint]

/-- Walk `revOrder` (the elimination order in REVERSE, from last eliminated col 559 down to 0),
verifying triangularity with a `Nat` bitmask `zeroMask`. -/
def checkTriangularGo (bank : NodeBank) (guards : List FPoly) :
    List (ℕ × ℕ × ℤ × List ℕ) → ℕ → Bool
  | [], _ => true
  | (col, nodeIdx, intC, gExps) :: rest, zeroMask =>
    let row := bank.get nodeIdx
    let uPoly := buildUnitPoly guards intC gExps
    let rowOk :=
      (col < 560) && !izero intC &&
      row.any (fun p ↦ (p.1 == col) && pbeq p.2 uPoly) &&
      row.all (fun p ↦ if p.1 == col then pbeq p.2 uPoly else zeroMask.testBit p.1)
    rowOk && checkTriangularGo bank guards rest (zeroMask ||| (1 <<< col))

/-- Pure-kernel check that `revOrder` covers all 560 columns (`0..559`) and is unit-triangular in `bank`. -/
def checkTriangular (bank : NodeBank) (guards : List FPoly)
    (revOrder : List (ℕ × ℕ × ℤ × List ℕ)) : Bool :=
  let finalMask := revOrder.foldl (fun m e ↦ m ||| (1 <<< e.1)) 0
  (finalMask == (1 <<< 560) - 1) && checkTriangularGo bank guards revOrder 0

/-- Soundness of `checkBankStep`: if every node `< idx` evaluates to 0, then `bank.get idx` does too. -/
theorem linEval_bank_get_of_checkBankStep {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} {bank : NodeBank} {guards : List FPoly}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    {s : BankStep}
    (hprev : ∀ j < s.targetIdx, linEval c h (bank.get j) = 0)
    (hok : checkBankStep bank guards s = true) :
    linEval c h (bank.get s.targetIdx) = 0 := by
  cases s with
  | comb idx terms =>
    simp only [checkBankStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hlt, hbeq⟩ := hok
    dsimp only [BankStep.targetIdx]
    rw [← linEval_of_linBeq hbeq c h, linEval_linSum, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    change linEval c h (linScale p.2 (bank.get p.1)) = 0
    rw [linEval_linScale, hprev p.1 (hlt p hp), mul_zero]
  | divGuard idx prev gIdx =>
    simp only [checkBankStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨⟨hlt, hgn⟩, hbeq⟩ := hok
    have hscaled := linEval_of_linBeq hbeq c h
    rw [linEval_linScale, hprev prev hlt] at hscaled
    have hg_mem : guards.getD gIdx [] ∈ guards := by
      by_cases hi : gIdx < guards.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      · exfalso
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none] at hgn
        simp [fpolyEmpty] at hgn
    exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt idx prev d =>
    simp only [checkBankStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨⟨hlt, hdn⟩, hbeq⟩ := hok
    have hscaled := linEval_of_linBeq hbeq c h
    rw [linEval_linScale, hprev prev hlt] at hscaled
    have hd_ne : d ≠ 0 := fun h0 ↦ by subst h0; simp [izero] at hdn
    have hdK : FPoly.eval [(d, [])] c ≠ 0 := by simp [FPoly.eval, FMono.eval, hd_ne]
    exact (mul_eq_zero.mp hscaled).resolve_left hdK

/-- Soundness of `checkTriangular`: if all nodes `< totalNodes` evaluate to 0 and `checkTriangular`
returns `true`, then `h k = 0` for all `k < 560`! -/
theorem eq_zero_of_checkTriangular {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} {bank : NodeBank} {guards : List FPoly}
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hbank : ∀ idx, linEval c h (bank.get idx) = 0)
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (htri : checkTriangular bank guards revOrder = true) :
    ∀ k : Fin 560, h k.val = 0 := by
  simp only [checkTriangular, Bool.and_eq_true, beq_iff_eq] at htri
  obtain ⟨hmask, hgo⟩ := htri
  have hbit_zero : ∀ (ls : List (ℕ × ℕ × ℤ × List ℕ)) (mask : ℕ),
      (∀ j, mask.testBit j = true → h j = 0) →
      checkTriangularGo bank guards ls mask = true →
      ∀ j, (ls.foldl (fun m e ↦ m ||| (1 <<< e.1)) mask).testBit j = true → h j = 0 := by
    intro ls
    induction ls with
    | nil => intro mask hm _ j hj; exact hm j hj
    | cons entry rest ih =>
      rcases entry with ⟨col, nodeIdx, intC, gExps⟩
      intro mask hm hchk
      simp only [checkTriangularGo, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.any_eq_true, List.all_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hcol, hnz⟩, ⟨⟨pcol, ppoly⟩, hpmem, hpcol, hppoly⟩⟩, hall⟩, hrest⟩ := hchk
      subst hpcol
      have hint_ne : intC ≠ 0 := fun h0 ↦ by subst h0; simp [izero] at hnz
      have hu_ne : FPoly.eval (buildUnitPoly guards intC gExps) c ≠ 0 :=
        eval_buildUnitPoly_ne_zero hguards hint_ne gExps
      -- Evaluate `linEval c h (bank.get nodeIdx) = 0`: every term with `p.1 ≠ pcol` has `h p.1 = 0`,
      -- and every term with `p.1 = pcol` has `FPoly.eval p.2 c = FPoly.eval uPoly c` (wait:
      -- in a canonical `LinRow` each column appears at most once; even simpler, let's check
      -- if `row` has `p.1 == col` appearing ONCE! Let's check: `row.countP (·.1 == col) == 1`!).
      -- Wait: if `pcol` appeared multiple times with the same nonzero `uPoly`, the sum would be `m * uPoly * h pcol = 0`
      -- which in `CharZero K` STILL implies `h pcol = 0` because `m ≥ 1` (`m : K ≠ 0`)!!
      have hrow0 : linEval c h (bank.get nodeIdx) = 0 := hbank nodeIdx
      have hsplit : ∀ (r : LinRow),
          (∀ p ∈ r, if p.1 = pcol then pbeq p.2 (buildUnitPoly guards intC gExps) = true
                    else mask.testBit p.1 = true) →
          linEval c h r =
            ((r.countP (fun p ↦ p.1 == pcol) : ℕ) : K) *
              (FPoly.eval (buildUnitPoly guards intC gExps) c * h pcol) := by
        intro r
        induction r with
        | nil => intro _; simp [linEval]
        | cons t ts iht =>
          intro hts
          have ht := hts t (List.mem_cons_self ..)
          have hrest' := iht (fun p hp ↦ hts p (List.mem_cons_of_mem t hp))
          rw [linEval_cons, hrest', List.countP_cons]
          by_cases htc : t.1 = pcol
          · simp only [htc, ite_true] at ht
            simp only [htc, beq_self_eq_true, ite_true, Nat.cast_add, Nat.cast_one, eq_of_pbeq ht]
            ring
          · simp only [htc, ite_false] at ht
            simp only [beq_false_of_ne htc, Bool.false_eq_true, ite_false, hm t.1 ht, mul_zero,
              zero_add, add_zero]
      have hcnt_pos : 0 < (bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) :=
        List.countP_pos_iff.mpr ⟨(pcol, ppoly), hpmem, beq_self_eq_true _⟩
      have hmul0 := hsplit (bank.get nodeIdx) (fun p hp ↦ by
        have h := hall p hp
        by_cases hpc : p.1 = pcol
        · simp only [hpc, ite_true] at h ⊢; exact h
        · simp only [hpc, ite_false] at h ⊢; exact h)
      rw [hrow0] at hmul0
      have hcnt_ne : (((bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) : ℕ) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcnt_pos)
      have hpcol0 : h pcol = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmul0.symm).resolve_left hcnt_ne)).resolve_left hu_ne
      refine ih (mask ||| (1 <<< pcol)) (fun j hj ↦ ?_) hrest
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj1 | hj2
      · exact hm j hj1
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hj2
        subst hj2; exact hpcol0
  have hall0 := hbit_zero revOrder 0 (fun _ h ↦ by simp at h) hgo
  rw [hmask] at hall0
  intro k
  refine hall0 k.val ?_
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact k.isLt

/-- Pure-kernel check that `stepChunks` covers every index `nInit, nInit + 1, ..., totalNodes - 1`
and `initChunks` covers every index `0, 1, ..., nInit - 1`. -/
def checkCoverage (nInit totalNodes : ℕ)
    (initChunks : List (List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26)))
    (stepChunks : List (List BankStep)) : Bool :=
  let initIdxs := initChunks.flatMap (·.map Prod.fst)
  let stepIdxs := stepChunks.flatMap (·.map BankStep.targetIdx)
  (initIdxs == List.range nInit) &&
    (stepIdxs == (List.range (totalNodes - nInit)).map (· + nInit))

/-- **Master Sharded Chart Rigidity Theorem:**
Proves `homogSqPart 3 P = 0` on chart `r axis ≠ 1 ∧ r axis ≠ -1` directly from the chunked
`initChunks`, `stepChunks`, coverage check, and triangularity check! -/
theorem torus_deg3_chart_eq_zero {K : Type*} [Field K] [CharZero K]
    (axis : Fin 4) {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (hne1 : r axis ≠ 1) (hneneg1 : r axis ≠ -1)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0)
    {bank : NodeBank} {nInit totalNodes : ℕ}
    {initChunks : List (List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26))}
    {stepChunks : List (List BankStep)}
    {revOrder : List (ℕ × ℕ × ℤ × List ℕ)}
    (hcov : checkCoverage nInit totalNodes initChunks stepChunks = true)
    (hinit : ∀ ch ∈ initChunks, checkInitChunk bank ch = true)
    (hsteps : ∀ ch ∈ stepChunks, checkStepChunk bank (deg3Guards axis) ch = true)
    (htri : checkTriangular bank (deg3Guards axis) revOrder = true)
    (hbound : ∀ e ∈ revOrder, e.2.1 < totalNodes) :
    homogSqPart 3 P = 0 := by
  have hguards := eval_deg3Guards_ne_zero hr hne1 hneneg1
  simp only [checkCoverage, Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨hinit_range, hstep_range⟩ := hcov
  -- Prove by strong induction on `idx < totalNodes` that `linEval (extR r) (extC (cubicCoeffs P)) (bank.get idx) = 0`.
  have hbank_lt : ∀ idx, idx < totalNodes →
      linEval (extR r) (extC (cubicCoeffs P)) (bank.get idx) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hlt
      by_cases hi : idx < nInit
      · have hmem : idx ∈ initChunks.flatMap (·.map Prod.fst) := by
          rw [hinit_range]; exact List.mem_range.mpr hi
        rw [List.mem_flatMap] at hmem
        obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'
        obtain ⟨s, hs, rfl⟩ := hmem'
        have hok := List.all_eq_true.mp (hinit ch hch) s hs
        rw [← linEval_of_linBeq hok]
        exact linEval_deg3PolarRow_eq_zero hP hc h0 hg h2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      · have hge : nInit ≤ idx := Nat.not_lt.mp hi
        have hmem : idx ∈ stepChunks.flatMap (·.map BankStep.targetIdx) := by
          rw [hstep_range, List.mem_map]
          exact ⟨idx - nInit, List.mem_range.mpr (by omega), by omega⟩
        rw [List.mem_flatMap] at hmem
        obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'
        obtain ⟨s, hs, hs_eq⟩ := hmem'
        have hok := List.all_eq_true.mp (hsteps ch hch) s hs
        rw [← hs_eq]
        exact linEval_bank_get_of_checkBankStep hguards
          (fun j hj ↦ ih j (by omega) (by omega)) hok
  -- Restrict `bank` outside `< totalNodes` by passing a bounded bank? Even simpler:
  -- `checkTriangular` only reads `e.2.1 < totalNodes`! Let's build a masked lookup or prove directly:
  have hzero_all : ∀ k : Fin 560, cubicCoeffs P k = 0 := by
    -- Create a virtual bank that matches `bank` on `< totalNodes` and `[]` elsewhere, or just note
    -- `eq_zero_of_checkTriangular` only uses `hbank` on `e.2.1` for `e ∈ revOrder`!
    -- Actually `bank.get idx` for `idx < totalNodes` is all we need; let's prove via `eq_zero_of_checkTriangular`
    -- by replacing `bank`? No, let's check: in `eq_zero_of_checkTriangular` we assumed `∀ idx`,
    -- let's just check `bank.get idx = []` or pass `hbank_bound` directly!
    -- Wait: let's prove `∀ k : Fin 560, extC (cubicCoeffs P) k.val = 0` directly from `hbank_lt` & `hbound`!
    simp only [checkTriangular, Bool.and_eq_true, beq_iff_eq] at htri
    obtain ⟨hmask, hgo⟩ := htri
    have hbit_zero : ∀ (ls : List (ℕ × ℕ × ℤ × List ℕ)) (mask : ℕ),
        (∀ e ∈ ls, e.2.1 < totalNodes) →
        (∀ j, mask.testBit j = true → extC (cubicCoeffs P) j = 0) →
        checkTriangularGo bank (deg3Guards axis) ls mask = true →
        ∀ j, (ls.foldl (fun m e ↦ m ||| (1 <<< e.1)) mask).testBit j = true →
          extC (cubicCoeffs P) j = 0 := by
      intro ls
      induction ls with
      | nil => intro mask _ hm _ j hj; exact hm j hj
      | cons entry rest ih =>
        rcases entry with ⟨col, nodeIdx, intC, gExps⟩
        intro mask hbl hm hchk
        simp only [checkTriangularGo, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          List.any_eq_true, List.all_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨hcol, hnz⟩, ⟨⟨pcol, ppoly⟩, hpmem, hpcol, hppoly⟩⟩, hall⟩, hrest⟩ := hchk
        subst hpcol
        have hint_ne : intC ≠ 0 := fun h0 ↦ by subst h0; simp [izero] at hnz
        have hu_ne : FPoly.eval (buildUnitPoly (deg3Guards axis) intC gExps) (extR r) ≠ 0 :=
          eval_buildUnitPoly_ne_zero hguards hint_ne gExps
        have hrow0 : linEval (extR r) (extC (cubicCoeffs P)) (bank.get nodeIdx) = 0 :=
          hbank_lt nodeIdx (hbl _ (List.mem_cons_self ..))
        have hsplit : ∀ (row : LinRow),
            (∀ p ∈ row, if p.1 = pcol then pbeq p.2 (buildUnitPoly (deg3Guards axis) intC gExps) = true
                      else mask.testBit p.1 = true) →
            linEval (extR r) (extC (cubicCoeffs P)) row =
              ((row.countP (fun p ↦ p.1 == pcol) : ℕ) : K) *
                (FPoly.eval (buildUnitPoly (deg3Guards axis) intC gExps) (extR r) *
                  extC (cubicCoeffs P) pcol) := by
          intro row
          induction row with
          | nil => intro _; simp [linEval]
          | cons t ts iht =>
            intro hts
            have ht := hts t (List.mem_cons_self ..)
            have hrest' := iht (fun p hp ↦ hts p (List.mem_cons_of_mem t hp))
            rw [linEval_cons, hrest', List.countP_cons]
            by_cases htc : t.1 = pcol
            · simp only [htc, ite_true] at ht
              simp only [htc, beq_self_eq_true, ite_true, Nat.cast_add, Nat.cast_one, eq_of_pbeq ht]
              ring
            · simp only [htc, ite_false] at ht
              simp only [beq_false_of_ne htc, Bool.false_eq_true, ite_false, hm t.1 ht, mul_zero,
                zero_add, add_zero]
        have hcnt_pos : 0 < (bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) :=
          List.countP_pos_iff.mpr ⟨(pcol, ppoly), hpmem, beq_self_eq_true _⟩
        have hmul0 := hsplit (bank.get nodeIdx) (fun p hp ↦ by
          have h := hall p hp
          by_cases hpc : p.1 = pcol
          · simp only [hpc, ite_true] at h ⊢; exact h
          · simp only [hpc, ite_false] at h ⊢; exact h)
        rw [hrow0] at hmul0
        have hcnt_ne : (((bank.get nodeIdx).countP (fun p ↦ p.1 == pcol) : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcnt_pos)
        have hpcol0 : extC (cubicCoeffs P) pcol = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hmul0.symm).resolve_left hcnt_ne)).resolve_left hu_ne
        refine ih (mask ||| (1 <<< pcol))
          (fun e he ↦ hbl e (List.mem_cons_of_mem _ he)) (fun j hj ↦ ?_) hrest
        rw [Nat.testBit_or, Bool.or_eq_true] at hj
        rcases hj with hj1 | hj2
        · exact hm j hj1
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hj2
          subst hj2; exact hpcol0
    have hall0 := hbit_zero revOrder 0 hbound (fun _ h ↦ by simp at h) hgo
    rw [hmask] at hall0
    intro k
    have hk := hall0 k.val (by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact k.isLt)
    simpa [extC, k.isLt] using hk
  rw [homogSqPart_three_eq_sum_triples]
  refine Finset.sum_eq_zero fun k _ ↦ by rw [hzero_all k, map_zero, zero_mul]

/-! ## 5. Coordinate-reversal (`Fin.rev`) symmetry transfer for `homogSqPart 3` -/

private noncomputable def rev4AlgEquiv {K : Type*} [CommRing K] :
    MvPolynomial (Vertex 4) K ≃ₐ[K] MvPolynomial (Vertex 4) K :=
  MvPolynomial.renameEquiv K ⟨revV4, revV4, revV4_revV4, revV4_revV4⟩

theorem torus_deg3_of_rev {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K}
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0)
    (hrev : ∀ (P' : MvPolynomial (Vertex 4) K),
      (∀ v, P'.degreeOf v ≤ 1) →
      Consistent5 (polyFn P') →
      eval 0 P' = 0 →
      (∀ v, eval 0 (pderiv v P') = segreGrad (r ∘ Fin.rev) (vtxBit v)) →
      homogSqPart 2 P' = 0 →
      homogSqPart 3 P' = 0) :
    homogSqPart 3 P = 0 := by
  let eV : Vertex 4 ≃ Vertex 4 := ⟨revV4, revV4, revV4_revV4, revV4_revV4⟩
  let P' : MvPolynomial (Vertex 4) K := MvPolynomial.rename eV P
  have hP'_eval : polyFn P' = fun g ↦ polyFn P (fun v ↦ g (revV4 v)) := by
    funext g; simp [P', polyFn, eval_rename, eV]; rfl
  have hP'_ma : ∀ v, P'.degreeOf v ≤ 1 := by
    intro v
    have h1 := hP (revV4 v)
    have h2 := MvPolynomial.degreeOf_rename_of_injective (p := P) eV.injective (revV4 v)
    rw [show eV (revV4 v) = v from revV4_revV4 v] at h2
    change P'.degreeOf v ≤ 1
    rw [show P' = MvPolynomial.rename eV P from rfl, h2]
    exact h1
  have hP'_cons : Consistent5 (polyFn P') := by
    rw [hP'_eval]; exact consistent5_rev hc
  have hP'_0 : eval 0 P' = 0 := by
    change polyFn P' 0 = 0; rw [hP'_eval]; exact h0
  have hP'_g : ∀ v, eval 0 (pderiv v P') = segreGrad (r ∘ Fin.rev) (vtxBit v) := by
    intro v
    have hp : pderiv v P' = MvPolynomial.rename eV (pderiv (revV4 v) P) := by
      have hcomm : ∀ Q : MvPolynomial (Vertex 4) K,
          pderiv v (MvPolynomial.rename eV Q) = MvPolynomial.rename eV (pderiv (revV4 v) Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | mul_X p u ih =>
          simp only [map_mul, rename_X, Derivation.leibniz, map_add, ih, smul_eq_mul, pderiv_X]
          by_cases huv : eV u = v
          · have h1 : u = revV4 v := by rw [← huv]; exact (revV4_revV4 u).symm
            rw [h1, show eV (revV4 v) = v from revV4_revV4 v]
            simp
          · have h1 : u ≠ revV4 v := fun h ↦ huv (by rw [h]; exact revV4_revV4 v)
            rw [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne h1]
            simp
      exact hcomm P
    rw [hp, eval_rename]
    have hz : ((0 : Vertex 4 → K) ∘ eV) = 0 := rfl
    rw [hz, hg (revV4 v)]
    have hbit : vtxBit (revV4 v) = revBit (vtxBit v) := by
      conv_lhs => rw [← vtx_vtxBit v]
      rw [← vtx_revBit, vtxBit_vtx]
    rw [hbit, ← segreGrad_rev]; rfl
  have hhom_ren : ∀ d : ℕ, homogSqPart d P' = MvPolynomial.rename eV (homogSqPart d P) := by
    intro d
    classical
    unfold homogSqPart
    rw [map_sum]
    refine Finset.sum_bij (fun S _ ↦ S.map eV.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S1 _ S2 _ h
      ext u
      have := congrArg (eV u ∈ ·) h
      simpa [Finset.mem_map] using this
    · intro T hT
      refine ⟨T.map eV.symm.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext u; simp [eV]
    · intro S _
      rw [map_mul, rename_C, map_prod]
      congr 1
      · have hcoeff : P'.coeff (sqExp S) = P.coeff (sqExp (S.map eV.toEmbedding)) := by
          have hsq' : ∀ u, sqExp S (eV u) = Finsupp.mapDomain eV (sqExp (S.map eV.toEmbedding)) (eV u) := by
            intro u
            rw [Finsupp.mapDomain_apply_of_injective eV.injective, sqExp_apply, sqExp_apply]
            simp [eV]
          have hsq_eq : sqExp S = Finsupp.mapDomain eV (sqExp (S.map eV.toEmbedding)) := by
            ext u; have := hsq' (eV u); simpa [eV] using this
          rw [hsq_eq, MvPolynomial.coeff_rename_mapDomain _ eV.injective]
        exact congrArg C hcoeff
      · rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun u _ ↦ by simp [eV]
  have hP'_2 : homogSqPart 2 P' = 0 := by rw [hhom_ren 2, h2, map_zero]
  have hP'_3 : homogSqPart 3 P' = 0 := hrev P' hP'_ma hP'_cons hP'_0 hP'_g hP'_2
  rw [hhom_ren 3] at hP'_3
  exact MvPolynomial.rename_injective eV eV.injective (by simpa using hP'_3)

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
