module

public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.PolyReflect
public import IntegrableSystems.BHCC.QuadricCert.JetEngine

/-!
# Cached pure-kernel jet evaluators and O(log N) trie SLP checker for O1 Torus certificates

Zero `sorry`, zero `native_decide`, standard axioms only.
Eliminates the quadratic/recomputation bottlenecks when running large pure-kernel
`decide +kernel` certificates:
1. O(1) geometry lookups (`insertBitFast`, `initIdxOptFast`, `missBitFast`, literal `pairTriples`);
2. Cached `Vec16` / `Vec5` evaluators `fastSecondJetRowOfTangent`, `fastSecondJetRow`, and
   `fastEvalΔ3Sym` that compute `g`, `L1`, `T1`, `B2`, `Q2`, `B3` exactly once per tangent and
   short-circuit empty polynomials;
3. Fixed-depth binary-trie `RowTrie` giving O(log N) lookup and insertion in `fastSlpTargetsOk`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.Torus

open Cube CubeType.TropicalCross CubeType.JetCert

/-! ## 1. O(1) geometry helpers and fixed-size caches -/

/-- Fast sparse product that short-circuits on empty polynomials. -/
def fastPmul (a b : FPoly) : FPoly :=
  if fpolyEmpty a || fpolyEmpty b then [] else pmul a b

theorem eval_fastPmul {K : Type*} [CommRing K] (a b : FPoly) (c : ℕ → K) :
    FPoly.eval (fastPmul a b) c = FPoly.eval a c * FPoly.eval b c := by
  unfold fastPmul
  split_ifs with h
  · rcases Bool.or_eq_true_iff.mp h with ha | hb
    · rw [eval_eq_zero_of_fpolyEmpty ha c, zero_mul]; rfl
    · rw [eval_eq_zero_of_fpolyEmpty hb c, mul_zero]; rfl
  · exact eval_pmul a b c

/-- Fixed 5-element cache (avoids recomputing `L1`, `B2`, `B3`). -/
structure Vec5 (α : Type*) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

def Vec5.get {α : Type*} (v : Vec5 α) (i : Fin 5) : α :=
  match i.val with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | _ => v.v4

def Vec5.ofFn {α : Type*} (f : Fin 5 → α) : Vec5 α :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

theorem Vec5.get_ofFn {α : Type*} (f : Fin 5 → α) (i : Fin 5) :
    (Vec5.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- Fixed 16-element cache (avoids recomputing `segreGradSym`). -/
structure Vec16 (α : Type*) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α
  v12 : α
  v13 : α
  v14 : α
  v15 : α

def Vec16.get {α : Type*} (v : Vec16 α) (i : Fin 16) : α :=
  match i.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7
  | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11
  | 12 => v.v12 | 13 => v.v13 | 14 => v.v14 | _ => v.v15

def Vec16.ofFn {α : Type*} (f : Fin 16 → α) : Vec16 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

theorem Vec16.get_ofFn {α : Type*} (f : Fin 16 → α) (i : Fin 16) :
    (Vec16.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- O(1) bit insertion matching `insertBit`. -/
def insertBitFast (v : Fin 16) (i : Fin 5) (b : Bool) : Fin 32 :=
  let low := v.val &&& ((1 <<< i.val) - 1)
  let high := (v.val >>> i.val) <<< (i.val + 1)
  let bit := if b then 1 <<< i.val else 0
  ⟨(low ||| bit ||| high) % 32, Nat.mod_lt _ (by decide)⟩

theorem insertBitFast_eq (v : Fin 16) (i : Fin 5) (b : Bool) :
    insertBitFast v i b = insertBit v i b := by
  revert v i b; decide +kernel

/-- O(1) initial-vertex lookup matching `initIdxOpt`. -/
def initIdxOptFast (w : Fin 32) : Option (Fin 26) :=
  match w.val with
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3
  | 4 => some 4 | 5 => some 5 | 6 => some 6 | 7 => some 7
  | 8 => some 8 | 9 => some 9 | 10 => some 10 | 11 => some 11
  | 12 => some 12 | 13 => some 13 | 14 => some 14
  | 16 => some 15 | 17 => some 16 | 18 => some 17 | 19 => some 18
  | 20 => some 19 | 21 => some 20 | 22 => some 21
  | 24 => some 22 | 25 => some 23 | 26 => some 24
  | 28 => some 25
  | _ => none

theorem initIdxOptFast_eq (w : Fin 32) : initIdxOptFast w = initIdxOpt w := by
  revert w; decide +kernel

/-- O(1) missing-coordinate lookup matching `missBit` on weight-4 vertices. -/
def missBitFast (w : Fin 32) : Fin 5 :=
  match w.val with
  | 30 => 0
  | 29 => 1
  | 27 => 2
  | 23 => 3
  | 15 => 4
  | _ => 0

theorem missBitFast_eq (w : Fin 32) (hw : w ≠ 31) (hn : initIdxOpt w = none) :
    missBitFast w = missBit w := by
  revert w hw hn; decide +kernel

/-- Literal list `[0, ..., 14]` of non-top 4-cube vertices. -/
def fin15List : List (Fin 16) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

theorem sum_fin15List {K : Type*} [AddCommMonoid K] (f : Fin 16 → K) :
    (fin15List.map f).sum = ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, f v := by
  have heq : fin15List = (List.finRange 16).filter (· ≠ 15) := by decide +kernel
  rw [heq, ← List.sum_toFinset _ ((List.nodup_finRange 16).filter _)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp [Finset.mem_erase]

/-- Literal list of the 4 weight-3 vertices `(v, missBit (insertBit v i true))` on upper face `i`. -/
def lowRefsFast (i : Fin 5) : List (Fin 16 × Fin 5) :=
  match i.val with
  | 0 => [(7, 4), (11, 3), (13, 2), (14, 1)]
  | 1 => [(7, 4), (11, 3), (13, 2), (14, 0)]
  | 2 => [(7, 4), (11, 3), (13, 1), (14, 0)]
  | 3 => [(7, 4), (11, 2), (13, 1), (14, 0)]
  | _ => [(7, 3), (11, 2), (13, 1), (14, 0)]

/-- Literal list of all 120 `(k, u, v)` triples matching `(k, pairOf k)`. -/
def pairTriples : List (Fin 120 × Fin 16 × Fin 16) :=
  [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 0, 5), (5, 0, 6), (6, 0, 7), (7, 0, 8),
   (8, 0, 9), (9, 0, 10), (10, 0, 11), (11, 0, 12), (12, 0, 13), (13, 0, 14), (14, 0, 15),
   (15, 1, 2), (16, 1, 3), (17, 1, 4), (18, 1, 5), (19, 1, 6), (20, 1, 7), (21, 1, 8),
   (22, 1, 9), (23, 1, 10), (24, 1, 11), (25, 1, 12), (26, 1, 13), (27, 1, 14), (28, 1, 15),
   (29, 2, 3), (30, 2, 4), (31, 2, 5), (32, 2, 6), (33, 2, 7), (34, 2, 8), (35, 2, 9),
   (36, 2, 10), (37, 2, 11), (38, 2, 12), (39, 2, 13), (40, 2, 14), (41, 2, 15),
   (42, 3, 4), (43, 3, 5), (44, 3, 6), (45, 3, 7), (46, 3, 8), (47, 3, 9), (48, 3, 10),
   (49, 3, 11), (50, 3, 12), (51, 3, 13), (52, 3, 14), (53, 3, 15),
   (54, 4, 5), (55, 4, 6), (56, 4, 7), (57, 4, 8), (58, 4, 9), (59, 4, 10), (60, 4, 11),
   (61, 4, 12), (62, 4, 13), (63, 4, 14), (64, 4, 15),
   (65, 5, 6), (66, 5, 7), (67, 5, 8), (68, 5, 9), (69, 5, 10), (70, 5, 11), (71, 5, 12),
   (72, 5, 13), (73, 5, 14), (74, 5, 15),
   (75, 6, 7), (76, 6, 8), (77, 6, 9), (78, 6, 10), (79, 6, 11), (80, 6, 12), (81, 6, 13),
   (82, 6, 14), (83, 6, 15),
   (84, 7, 8), (85, 7, 9), (86, 7, 10), (87, 7, 11), (88, 7, 12), (89, 7, 13), (90, 7, 14),
   (91, 7, 15),
   (92, 8, 9), (93, 8, 10), (94, 8, 11), (95, 8, 12), (96, 8, 13), (97, 8, 14), (98, 8, 15),
   (99, 9, 10), (100, 9, 11), (101, 9, 12), (102, 9, 13), (103, 9, 14), (104, 9, 15),
   (105, 10, 11), (106, 10, 12), (107, 10, 13), (108, 10, 14), (109, 10, 15),
   (110, 11, 12), (111, 11, 13), (112, 11, 14), (113, 11, 15),
   (114, 12, 13), (115, 12, 14), (116, 12, 15),
   (117, 13, 14), (118, 13, 15),
   (119, 14, 15)]

theorem pairTriples_eq : pairTriples = (List.finRange 120).map fun k ↦ (k, pairOf k) := by
  decide +kernel

theorem sum_pairTriples {K : Type*} [AddCommMonoid K] (f : Fin 120 × Fin 16 × Fin 16 → K) :
    (pairTriples.map f).sum = ∑ k : Fin 120, f (k, pairOf k) := by
  rw [pairTriples_eq, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange 120)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp

/-! ## 2. Cached fast second-jet row generator -/

/-- Precompute the 16 Segre gradient polynomials once. -/
def gradCache (rSym : Fin 4 → FPoly) : Vec16 FPoly :=
  Vec16.ofFn fun v ↦ segreGradSym rSym v

/-- Fast `L1` using cached gradients `g`. -/
def L1Fast (g : Vec16 FPoly) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 16 <| fin15List.map fun v ↦
    match initIdxOptFast (insertBitFast v j false) with
    | some a => if izero (e a) then [] else pscale (e a, []) (g.get v)
    | none => []

/-- Fast `z1` lookup using cached `L1` values `l1` and `t1`. -/
def z1Fast (e : Fin 26 → ℤ) (l1 : Vec5 FPoly) (t1 : FPoly) (w : Fin 32) : FPoly :=
  match initIdxOptFast w with
  | some a => if izero (e a) then [] else [(e a, [])]
  | none => if w = 31 then t1 else l1.get (missBitFast w)

/-- Fast `T1` at face 0 using cached `g` and `l1`. -/
def T1Fast0 (g : Vec16 FPoly) (e : Fin 26 → ℤ) (l1 : Vec5 FPoly) : FPoly :=
  pscale (-1, []) <| psum 16 <| fin15List.map fun v ↦
    fastPmul (g.get v) (z1Fast e l1 [] (insertBitFast v 0 true))

/-- Cached `q2Coeff` on face `i` for a pair `(u, v)`. -/
def q2CoeffFast (g : Vec16 FPoly) (e : Fin 26 → ℤ) (l1 : Vec5 FPoly) (t1 : FPoly)
    (i : Fin 5) (u v : Fin 16) : FPoly :=
  let up := pscale (-1, []) (fastPmul (z1Fast e l1 t1 (insertBitFast u i true))
                                      (z1Fast e l1 t1 (insertBitFast v i true)))
  let lows := (lowRefsFast i).map fun p ↦
    let prod := fastPmul (z1Fast e l1 [] (insertBitFast u p.2 false))
                         (z1Fast e l1 [] (insertBitFast v p.2 false))
    fastPmul (g.get p.1) prod
  padd up (psum 8 lows)

/-- Cached fast second-jet `LinRow` for `Q2(face) - Q2(0)` along integer tangent `e`. -/
def fastSecondJetRowOfTangent (g : Vec16 FPoly) (face : Fin 5) (e : Fin 26 → ℤ) : LinRow :=
  let l1 := Vec5.ofFn (L1Fast g e)
  let t1 := T1Fast0 g e l1
  pairTriples.filterMap fun p ↦
    let c := padd (q2CoeffFast g e l1 t1 face p.2.1 p.2.2)
                  (pscale (-1, []) (q2CoeffFast g e l1 t1 0 p.2.1 p.2.2))
    if fpolyEmpty c then none else some (p.1.val, c)

/-- Cached fast second-jet `LinRow` for monomial `e_a * e_b` on face `face`. -/
def fastSecondJetRow (g : Vec16 FPoly) (face : Fin 5) (a b : Fin 26) : LinRow :=
  if a = b then
    fastSecondJetRowOfTangent g face (basisInt a)
  else
    linAdd
      (fastSecondJetRowOfTangent g face (fun x ↦ basisInt a x + basisInt b x))
      (linScale [(-1, [])]
        (linAdd (fastSecondJetRowOfTangent g face (basisInt a))
                (fastSecondJetRowOfTangent g face (basisInt b))))

section FastSecondJetSoundness

variable {K : Type*} [CommRing K]

private theorem eval_L1Fast (rSym : Fin 4 → FPoly) (c : ℕ → K) (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (L1Fast (gradCache rSym) e j) c =
      L1 (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) j := by
  unfold L1Fast L1 gradCache
  rw [eval_pscale, eval_psum, List.map_map, sum_fin15List]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [insertBitFast_eq, initIdxOptFast_eq, Vec16.get_ofFn]
  cases initIdxOpt (insertBit v j false) with
  | none => simp
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · rw [eval_pscale, eval_segreGradSym]; simp [mul_comm]

private theorem eval_z1Fast (rSym : Fin 4 → FPoly) (c : ℕ → K) (e : Fin 26 → ℤ)
    (t1 : FPoly) (w : Fin 32) :
    FPoly.eval (z1Fast e (Vec5.ofFn (L1Fast (gradCache rSym) e)) t1 w) c =
      z1Val (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) (FPoly.eval t1 c) w := by
  unfold z1Fast z1Val
  rw [initIdxOptFast_eq]
  cases ho : initIdxOpt w with
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp [FPoly.eval]
  | none =>
    dsimp only
    split_ifs with hw
    · rfl
    · rw [Vec5.get_ofFn, missBitFast_eq w hw ho, eval_L1Fast]

private theorem eval_gradCache_get (rSym : Fin 4 → FPoly) (c : ℕ → K) (v : Fin 16) :
    FPoly.eval ((gradCache rSym).get v) c = segreGrad (fun i ↦ FPoly.eval (rSym i) c) v := by
  simp [gradCache, Vec16.get_ofFn, eval_segreGradSym]

private theorem eval_T1Fast0 (rSym : Fin 4 → FPoly) (c : ℕ → K) (e : Fin 26 → ℤ) :
    FPoly.eval (T1Fast0 (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))) c =
      T1 (fun i ↦ FPoly.eval (rSym i) c) (fun a ↦ (e a : K)) 0 := by
  unfold T1Fast0 T1
  rw [eval_pscale, eval_psum, List.map_map, sum_fin15List]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [eval_fastPmul, eval_gradCache_get, insertBitFast_eq, eval_z1Fast]

private theorem sum_lowRefsFast (i : Fin 5) (f : Fin 16 → Fin 5 → K) :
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
  rw [hcheck i, ← sum_fin15List]
  generalize fin15List = l
  induction l with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp [ih]
    | none =>
      split_ifs
      · simp [ih]
      · simp [ih]

private theorem eval_q2CoeffFast (rSym : Fin 4 → FPoly) (c : ℕ → K) (h : Fin 120 → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    let g := gradCache rSym
    let l1 := Vec5.ofFn (L1Fast g e)
    let t1 := T1Fast0 g e l1
    ∑ k : Fin 120, FPoly.eval (q2CoeffFast g e l1 t1 i (pairOf k).1 (pairOf k).2) c * h k =
      Q2 (fun m ↦ FPoly.eval (rSym m) c) h (fun a ↦ (e a : K)) i := by
  intro g l1 t1
  set r : Fin 4 → K := fun m ↦ FPoly.eval (rSym m) c
  set eK : Fin 26 → K := fun a ↦ (e a : K)
  have hterm (k : Fin 120) :
      FPoly.eval (q2CoeffFast g e l1 t1 i (pairOf k).1 (pairOf k).2) c =
        -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
          z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) +
        ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v *
            (match initIdxOpt (insertBit v i true) with
             | some _ => 0
             | none =>
               if insertBit v i true = 31 then 0
               else z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                    z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) := by
    unfold q2CoeffFast
    rw [eval_padd, eval_pscale, eval_fastPmul, insertBitFast_eq, insertBitFast_eq,
      eval_z1Fast, eval_z1Fast, eval_T1Fast0, eval_psum, List.map_map]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    congr 1
    have hlow := sum_lowRefsFast i (fun v j ↦
      segreGrad r v *
        (z1Val r eK 0 (insertBit (pairOf k).1 j false) *
         z1Val r eK 0 (insertBit (pairOf k).2 j false)))
    have hmap : ((lowRefsFast i).map ((fun q ↦ FPoly.eval q c) ∘ fun p ↦
          fastPmul (g.get p.1)
            (fastPmul (z1Fast e l1 [] (insertBitFast (pairOf k).1 p.2 false))
                      (z1Fast e l1 [] (insertBitFast (pairOf k).2 p.2 false))))).sum =
        ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
          (z1Val r eK 0 (insertBit (pairOf k).1 p.2 false) *
           z1Val r eK 0 (insertBit (pairOf k).2 p.2 false))).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      simp [g, l1, eval_fastPmul, eval_gradCache_get, insertBitFast_eq, eval_z1Fast, r, eK]
    rw [hmap, hlow]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp
    | none => split_ifs <;> simp
  simp_rw [hterm, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold Q2
  have h1 : (∑ k : Fin 120,
      -(z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true)) * h k) =
      -∑ k : Fin 120, h k *
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).1 i true) *
        z1Val r eK (T1 r eK 0) (insertBit (pairOf k).2 i true) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, ∑ k : Fin 120,
      segreGrad r v *
        (match initIdxOpt (insertBit v i true) with
         | some _ => 0
         | none =>
           if insertBit v i true = 31 then 0
           else z1Val r eK 0 (insertBit (pairOf k).1 (missBit (insertBit v i true)) false) *
                z1Val r eK 0 (insertBit (pairOf k).2 (missBit (insertBit v i true)) false)) * h k) =
      -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad r v * z2Val r h eK 0 (insertBit v i true)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold z2Val
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp
    | none =>
      split_ifs
      · simp
      · unfold B2
        simp only [mul_neg, neg_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]
  ring

theorem linEval_fastSecondJetRowOfTangent (rSym : Fin 4 → FPoly) (c : ℕ → K) (h : Fin 120 → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    linEval c (extH h) (fastSecondJetRowOfTangent (gradCache rSym) face e) =
      Q2 (fun m ↦ FPoly.eval (rSym m) c) h (fun a ↦ (e a : K)) face -
      Q2 (fun m ↦ FPoly.eval (rSym m) c) h (fun a ↦ (e a : K)) 0 := by
  unfold fastSecondJetRowOfTangent
  dsimp only
  have hfm : ∀ (l : List (Fin 120 × Fin 16 × Fin 16)) (f : Fin 120 × Fin 16 × Fin 16 → FPoly),
      linEval c (extH h) (l.filterMap fun p ↦ if fpolyEmpty (f p) then none else some (p.1.val, f p)) =
      (l.map fun p ↦ FPoly.eval (f p) c * h p.1).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs with he
      · simp [eval_eq_zero_of_fpolyEmpty he c, ih]
      · simp [linEval_cons, extH, ih]
  rw [hfm, sum_pairTriples]
  simp only [eval_padd, eval_pscale, FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  have hsplit : (∑ k : Fin 120,
      (FPoly.eval (q2CoeffFast (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))
          (T1Fast0 (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))) face (pairOf k).1 (pairOf k).2) c +
       -FPoly.eval (q2CoeffFast (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))
          (T1Fast0 (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))) 0 (pairOf k).1 (pairOf k).2) c) * h k) =
      (∑ k : Fin 120,
        FPoly.eval (q2CoeffFast (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))
          (T1Fast0 (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))) face (pairOf k).1 (pairOf k).2) c * h k) -
      (∑ k : Fin 120,
        FPoly.eval (q2CoeffFast (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))
          (T1Fast0 (gradCache rSym) e (Vec5.ofFn (L1Fast (gradCache rSym) e))) 0 (pairOf k).1 (pairOf k).2) c * h k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, eval_q2CoeffFast, eval_q2CoeffFast]

end FastSecondJetSoundness

theorem linEval_fastSecondJetRowOfTangent_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rSym : Fin 4 → FPoly) (c : ℕ → K) (hr : ∀ i, FPoly.eval (rSym i) c = r i)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    linEval c (extH h) (fastSecondJetRowOfTangent (gradCache rSym) face e) = 0 := by
  rw [linEval_fastSecondJetRowOfTangent, show (fun m ↦ FPoly.eval (rSym m) c) = r from funext hr]
  exact secondJet_eq_zero hc face _

theorem linEval_fastSecondJetRow_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (face : Fin 5) (a b : Fin 26) :
    linEval (extR r) (extH h) (fastSecondJetRow (gradCache stdRSym) face a b) = 0 := by
  unfold fastSecondJetRow
  split_ifs
  · exact linEval_fastSecondJetRowOfTangent_eq_zero hc stdRSym (extR r) (eval_stdRSym r) face _
  · rw [linEval_linAdd, linEval_linScale, linEval_linAdd,
      linEval_fastSecondJetRowOfTangent_eq_zero hc stdRSym (extR r) (eval_stdRSym r) face _,
      linEval_fastSecondJetRowOfTangent_eq_zero hc stdRSym (extR r) (eval_stdRSym r) face _,
      linEval_fastSecondJetRowOfTangent_eq_zero hc stdRSym (extR r) (eval_stdRSym r) face _]
    ring

/-! ## 3. Cached fast third-jet evaluator (`fastEvalΔ3Sym`) -/

/-- Cached `B2` on lower face `j`. -/
def B2Fast (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ) (l1 : Vec5 FPoly) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| pairTriples.map fun p ↦
    let zu := z1Fast e l1 [] (insertBitFast p.2.1 j false)
    let zv := z1Fast e l1 [] (insertBitFast p.2.2 j false)
    let pr := fastPmul zu zv
    if fpolyEmpty pr then [] else fastPmul (hSym p.1) pr

/-- Cached `z2` lookup. -/
def z2Fast (b2 : Vec5 FPoly) (t2 : FPoly) (w : Fin 32) : FPoly :=
  match initIdxOptFast w with
  | some _ => []
  | none => if w = 31 then t2 else b2.get (missBitFast w)

/-- Cached `Q2` on upper face `i`. -/
def Q2Fast (g : Vec16 FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ)
    (l1 : Vec5 FPoly) (t1 : FPoly) (b2 : Vec5 FPoly) (i : Fin 5) : FPoly :=
  let linPart := pscale (-1, []) <| psum 8 <| (lowRefsFast i).map fun p ↦
    fastPmul (g.get p.1) (b2.get p.2)
  let quadPart := pscale (-1, []) <| psum 64 <| pairTriples.map fun p ↦
    let zu := z1Fast e l1 t1 (insertBitFast p.2.1 i true)
    let zv := z1Fast e l1 t1 (insertBitFast p.2.2 i true)
    let pr := fastPmul zu zv
    if fpolyEmpty pr then [] else fastPmul (hSym p.1) pr
  padd linPart quadPart

/-- Cached `B3` on lower face `j`. -/
def B3Fast (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ)
    (l1 : Vec5 FPoly) (b2 : Vec5 FPoly) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| pairTriples.map fun p ↦
    let u := insertBitFast p.2.1 j false
    let v := insertBitFast p.2.2 j false
    let s := padd (fastPmul (z1Fast e l1 [] u) (z2Fast b2 [] v))
                  (fastPmul (z2Fast b2 [] u) (z1Fast e l1 [] v))
    if fpolyEmpty s then [] else fastPmul (hSym p.1) s

/-- Cached `Q3` on upper face `i`. -/
def Q3Fast (g : Vec16 FPoly) (hSym : Fin 120 → FPoly) (e : Fin 26 → ℤ)
    (l1 : Vec5 FPoly) (t1 : FPoly) (b2 : Vec5 FPoly) (t2 : FPoly) (b3 : Vec5 FPoly)
    (i : Fin 5) : FPoly :=
  let linPart := pscale (-1, []) <| psum 8 <| (lowRefsFast i).map fun p ↦
    fastPmul (g.get p.1) (b3.get p.2)
  let quadPart := pscale (-1, []) <| psum 64 <| pairTriples.map fun p ↦
    let u := insertBitFast p.2.1 i true
    let v := insertBitFast p.2.2 i true
    let s := padd (fastPmul (z1Fast e l1 t1 u) (z2Fast b2 t2 v))
                  (fastPmul (z2Fast b2 t2 u) (z1Fast e l1 t1 v))
    if fpolyEmpty s then [] else fastPmul (hSym p.1) s
  padd linPart quadPart

/-- Cached symbolic third-jet discrepancy `Q3(face) - Q3(0)`: computes `g, L1, T1, B2, Q2(0), B3`
exactly once per call. -/
def fastEvalΔ3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (face : Fin 5)
    (e : Fin 26 → ℤ) : FPoly :=
  let g := gradCache rSym
  let l1 := Vec5.ofFn (L1Fast g e)
  let t1 := T1Fast0 g e l1
  let b2 := Vec5.ofFn (B2Fast hSym e l1)
  let t2 := Q2Fast g hSym e l1 t1 b2 0
  let b3 := Vec5.ofFn (B3Fast hSym e l1 b2)
  padd (Q3Fast g hSym e l1 t1 b2 t2 b3 face)
       (pscale (-1, []) (Q3Fast g hSym e l1 t1 b2 t2 b3 0))

section FastThirdJetSoundness

variable {K : Type*} [CommRing K]

private theorem eval_B2Fast (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (B2Fast hSym e (Vec5.ofFn (L1Fast (gradCache rSym) e)) j) c =
      B2 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) j := by
  unfold B2Fast B2
  rw [eval_pscale, eval_psum, List.map_map, sum_pairTriples]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with he
  · have h0 := eval_eq_zero_of_fpolyEmpty he c
    rw [eval_fastPmul, insertBitFast_eq, insertBitFast_eq, eval_z1Fast, eval_z1Fast] at h0
    simp only [FPoly.eval_nil] at h0 ⊢
    rw [mul_assoc, h0, mul_zero]
  · simp [eval_fastPmul, insertBitFast_eq, eval_z1Fast, mul_assoc]

private theorem eval_z2Fast (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (t2 : FPoly) (w : Fin 32) :
    FPoly.eval (z2Fast (Vec5.ofFn (B2Fast hSym e (Vec5.ofFn (L1Fast (gradCache rSym) e)))) t2 w) c =
      z2Val (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c)
        (fun a ↦ (e a : K)) (FPoly.eval t2 c) w := by
  unfold z2Fast z2Val
  rw [initIdxOptFast_eq]
  cases ho : initIdxOpt w with
  | some _ => rfl
  | none =>
    dsimp only
    split_ifs with hw
    · rfl
    · rw [Vec5.get_ofFn, missBitFast_eq w hw ho, eval_B2Fast]

private theorem eval_Q2Fast (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    let g := gradCache rSym
    let l1 := Vec5.ofFn (L1Fast g e)
    let t1 := T1Fast0 g e l1
    let b2 := Vec5.ofFn (B2Fast hSym e l1)
    FPoly.eval (Q2Fast g hSym e l1 t1 b2 i) c =
      Q2 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) i := by
  intro g l1 t1 b2
  unfold Q2Fast Q2
  rw [eval_padd, eval_pscale, eval_pscale, eval_psum, eval_psum, List.map_map, List.map_map,
    sum_pairTriples]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  rw [sub_eq_add_neg]
  congr 1
  · congr 1
    have hlow := sum_lowRefsFast i (fun v j ↦
      segreGrad (fun m ↦ FPoly.eval (rSym m) c) v *
        B2 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) j)
    have hmap : ((lowRefsFast i).map ((fun q ↦ FPoly.eval q c) ∘ fun p ↦ fastPmul (g.get p.1) (b2.get p.2))).sum =
        ((lowRefsFast i).map fun p ↦ segreGrad (fun m ↦ FPoly.eval (rSym m) c) p.1 *
          B2 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) p.2).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      simp [g, l1, b2, Vec5.get_ofFn, eval_fastPmul, eval_gradCache_get, eval_B2Fast]
    rw [hmap, hlow]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold z2Val
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp
    | none => split_ifs <;> simp
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with he
    · have h0 := eval_eq_zero_of_fpolyEmpty he c
      rw [eval_fastPmul, insertBitFast_eq, insertBitFast_eq, eval_z1Fast, eval_z1Fast,
        eval_T1Fast0] at h0
      simp only [FPoly.eval_nil]
      rw [mul_assoc, h0, mul_zero]
    · simp [g, l1, t1, eval_fastPmul, insertBitFast_eq, eval_z1Fast, eval_T1Fast0, mul_assoc]

private theorem eval_B3Fast (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    let g := gradCache rSym
    let l1 := Vec5.ofFn (L1Fast g e)
    let b2 := Vec5.ofFn (B2Fast hSym e l1)
    FPoly.eval (B3Fast hSym e l1 b2 j) c =
      B3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) j := by
  intro g l1 b2
  unfold B3Fast B3
  rw [eval_pscale, eval_psum, List.map_map, sum_pairTriples]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with he
  · have h0 := eval_eq_zero_of_fpolyEmpty he c
    rw [eval_padd, eval_fastPmul, eval_fastPmul, insertBitFast_eq, insertBitFast_eq,
      eval_z1Fast, eval_z2Fast, eval_z2Fast, eval_z1Fast] at h0
    simp only [FPoly.eval_nil] at h0 ⊢
    rw [h0, mul_zero]
  · simp [g, l1, b2, eval_fastPmul, eval_padd, insertBitFast_eq, eval_z1Fast, eval_z2Fast]

private theorem eval_Q3Fast (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    let g := gradCache rSym
    let l1 := Vec5.ofFn (L1Fast g e)
    let t1 := T1Fast0 g e l1
    let b2 := Vec5.ofFn (B2Fast hSym e l1)
    let t2 := Q2Fast g hSym e l1 t1 b2 0
    let b3 := Vec5.ofFn (B3Fast hSym e l1 b2)
    FPoly.eval (Q3Fast g hSym e l1 t1 b2 t2 b3 i) c =
      Q3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) i := by
  intro g l1 t1 b2 t2 b3
  unfold Q3Fast Q3
  rw [eval_padd, eval_pscale, eval_pscale, eval_psum, eval_psum, List.map_map, List.map_map,
    sum_pairTriples]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  rw [sub_eq_add_neg]
  congr 1
  · congr 1
    have hlow := sum_lowRefsFast i (fun v j ↦
      segreGrad (fun m ↦ FPoly.eval (rSym m) c) v *
        B3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) j)
    have hmap : ((lowRefsFast i).map ((fun q ↦ FPoly.eval q c) ∘ fun p ↦ fastPmul (g.get p.1) (b3.get p.2))).sum =
        ((lowRefsFast i).map fun p ↦ segreGrad (fun m ↦ FPoly.eval (rSym m) c) p.1 *
          B3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) p.2).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      simp [g, l1, b2, b3, Vec5.get_ofFn, eval_fastPmul, eval_gradCache_get, eval_B3Fast]
    rw [hmap, hlow]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold z3Val
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp
    | none => split_ifs <;> simp
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with he
    · have h0 := eval_eq_zero_of_fpolyEmpty he c
      rw [eval_padd, eval_fastPmul, eval_fastPmul, insertBitFast_eq, insertBitFast_eq,
        eval_z1Fast, eval_z2Fast, eval_z2Fast, eval_z1Fast, eval_T1Fast0, eval_Q2Fast] at h0
      simp only [FPoly.eval_nil]
      rw [h0, mul_zero]
    · simp [g, l1, t1, b2, t2, eval_fastPmul, eval_padd, insertBitFast_eq, eval_z1Fast, eval_z2Fast,
        eval_T1Fast0, eval_Q2Fast]

theorem eval_fastEvalΔ3Sym (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (fastEvalΔ3Sym rSym hSym face e) c =
      Q3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) face -
      Q3 (fun m ↦ FPoly.eval (rSym m) c) (fun k ↦ FPoly.eval (hSym k) c) (fun a ↦ (e a : K)) 0 := by
  unfold fastEvalΔ3Sym
  dsimp only
  rw [eval_padd, eval_pscale, eval_Q3Fast, eval_Q3Fast]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  ring

end FastThirdJetSoundness

theorem fastEvalΔ3Sym_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rSym : Fin 4 → FPoly) (hSym : Fin 120 → FPoly) (c : ℕ → K)
    (hr : ∀ i, FPoly.eval (rSym i) c = r i) (hh : ∀ k, FPoly.eval (hSym k) c = h k)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    FPoly.eval (fastEvalΔ3Sym rSym hSym face e) c = 0 := by
  rw [eval_fastEvalΔ3Sym, show (fun m ↦ FPoly.eval (rSym m) c) = r from funext hr,
    show (fun k ↦ FPoly.eval (hSym k) c) = h from funext hh]
  exact thirdJet_eq_zero hc face _

/-! ## 4. Fixed-depth O(log N) binary-trie SLP checker (`fastSlpTargetsOk`) -/

/-- Binary trie storing `LinRow`s by bit-decomposition of `ℕ` (O(log N) lookup and update). -/
inductive RowTrie where
  | empty
  | node (val : LinRow) (l r : RowTrie)

/-- Lookup in a `RowTrie` of fixed bit-depth `d`. -/
def RowTrie.get : ℕ → RowTrie → ℕ → LinRow
  | _, .empty, _ => []
  | 0, .node v _ _, _ => v
  | d + 1, .node _ l r, n =>
    if n % 2 == 0 then RowTrie.get d l (n / 2) else RowTrie.get d r (n / 2)

/-- Update in a `RowTrie` of fixed bit-depth `d`. -/
def RowTrie.set : ℕ → RowTrie → ℕ → LinRow → RowTrie
  | 0, _, _, v => .node v .empty .empty
  | d + 1, .empty, n, v =>
    if n % 2 == 0 then .node [] (RowTrie.set d .empty (n / 2) v) .empty
    else .node [] .empty (RowTrie.set d .empty (n / 2) v)
  | d + 1, .node x l r, n, v =>
    if n % 2 == 0 then .node x (RowTrie.set d l (n / 2) v) r
    else .node x l (RowTrie.set d r (n / 2) v)

/-- Load a list of initial rows into a `RowTrie` starting at index `idx`. -/
def RowTrie.ofListAux (d : ℕ) : RowTrie → ℕ → List LinRow → RowTrie × ℕ
  | t, idx, [] => (t, idx)
  | t, idx, r :: rs => RowTrie.ofListAux d (RowTrie.set d t idx r) (idx + 1) rs

/-- Fixed depth 12 supports up to `4096` rows per SLP with 12-step O(1) lookup/insert. -/
def trieDepth : ℕ := 12

def execElimStepTrie (t : RowTrie) (guards : List FPoly) : ElimStep → Option LinRow
  | .comb terms =>
    some (linSum 32 (terms.map fun p ↦ linScale p.2 (RowTrie.get trieDepth t p.1)))
  | .divGuard prev gIdx quot =>
    let g := guards.getD gIdx []
    let rPrev := RowTrie.get trieDepth t prev
    if !fpolyEmpty g && linBeq (linScale g quot) rPrev then some quot else none
  | .divInt prev d quot =>
    let rPrev := RowTrie.get trieDepth t prev
    if !izero d && linBeq (linScale [(d, [])] quot) rPrev then some quot else none

def runElimStepsTrie (guards : List FPoly) : RowTrie → ℕ → List ElimStep → Option RowTrie
  | t, _, [] => some t
  | t, nextIdx, s :: rest =>
    match execElimStepTrie t guards s with
    | some newRow => runElimStepsTrie guards (RowTrie.set trieDepth t nextIdx newRow) (nextIdx + 1) rest
    | none => none

def fastSlpTargetsOk (initRows : List LinRow) (guards : List FPoly) (steps : List ElimStep)
    (targets : List (ℕ × LinRow)) : Bool :=
  let (t0, n0) := RowTrie.ofListAux trieDepth .empty 0 initRows
  match runElimStepsTrie guards t0 n0 steps with
  | none => false
  | some finalT =>
    targets.all fun p ↦ linBeq (RowTrie.get trieDepth finalT p.1) p.2

section TrieSoundness

variable {K : Type*} [CommRing K]

def RowTrie.AllZero (c h : ℕ → K) : RowTrie → Prop
  | .empty => True
  | .node v l r => linEval c h v = 0 ∧ l.AllZero c h ∧ r.AllZero c h

private theorem RowTrie.get_eq_zero_of_allZero {c h : ℕ → K} {d : ℕ} {t : RowTrie}
    (ht : t.AllZero c h) (n : ℕ) :
    linEval c h (RowTrie.get d t n) = 0 := by
  induction d generalizing t n with
  | zero =>
    cases t with
    | empty => rfl
    | node v l r => exact ht.1
  | succ d ih =>
    cases t with
    | empty => rfl
    | node v l r =>
      unfold RowTrie.get
      split_ifs
      · exact ih ht.2.1 _
      · exact ih ht.2.2 _

private theorem RowTrie.set_allZero {c h : ℕ → K} {d : ℕ} {t : RowTrie}
    (ht : t.AllZero c h) (n : ℕ) {v : LinRow} (hv : linEval c h v = 0) :
    (RowTrie.set d t n v).AllZero c h := by
  induction d generalizing t n with
  | zero => exact ⟨hv, trivial, trivial⟩
  | succ d ih =>
    cases t with
    | empty =>
      unfold RowTrie.set
      split_ifs
      · exact ⟨rfl, ih (t := .empty) trivial _, trivial⟩
      · exact ⟨rfl, trivial, ih (t := .empty) trivial _⟩
    | node x l r =>
      unfold RowTrie.set
      split_ifs
      · exact ⟨ht.1, ih ht.2.1 _, ht.2.2⟩
      · exact ⟨ht.1, ht.2.1, ih ht.2.2 _⟩

private theorem RowTrie.ofListAux_allZero {c h : ℕ → K} {d : ℕ} {t : RowTrie} {idx : ℕ}
    {rows : List LinRow} (ht : t.AllZero c h) (hrows : ∀ r ∈ rows, linEval c h r = 0) :
    (RowTrie.ofListAux d t idx rows).1.AllZero c h := by
  induction rows generalizing t idx with
  | nil => exact ht
  | cons r rs ih =>
    exact ih (RowTrie.set_allZero ht idx (hrows r (by simp))) (fun x hx ↦ hrows x (by simp [hx]))

end TrieSoundness

private theorem execElimStepTrie_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {t : RowTrie} {guards : List FPoly} {s : ElimStep} {newRow : LinRow}
    (ht : t.AllZero c h)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hs : execElimStepTrie t guards s = some newRow) :
    linEval c h newRow = 0 := by
  cases s with
  | comb terms =>
    simp only [execElimStepTrie, Option.some.injEq] at hs
    rw [← hs, linEval_linSum, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, linEval_linScale, RowTrie.get_eq_zero_of_allZero ht, mul_zero]
  | divGuard prev gIdx quot =>
    simp only [execElimStepTrie, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hgn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs
      subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, RowTrie.get_eq_zero_of_allZero ht] at hscaled
      have hg_mem : guards.getD gIdx [] ∈ guards := by
        by_cases hi : gIdx < guards.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        · exfalso
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none] at hgn
          simp [fpolyEmpty] at hgn
      exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt prev d quot =>
    simp only [execElimStepTrie, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hdn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs
      subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, RowTrie.get_eq_zero_of_allZero ht] at hscaled
      have hd_ne : d ≠ 0 := by
        intro h0; subst h0; simp [izero] at hdn
      have hdK : FPoly.eval [(d, [])] c ≠ 0 := by
        simp [FPoly.eval, hd_ne]
      exact (mul_eq_zero.mp hscaled).resolve_left hdK

private theorem runElimStepsTrie_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (steps : List ElimStep) (t finalT : RowTrie) (nextIdx : ℕ)
    (ht : t.AllZero c h)
    (hrun : runElimStepsTrie guards t nextIdx steps = some finalT) :
    finalT.AllZero c h := by
  induction steps generalizing t nextIdx with
  | nil =>
    simp only [runElimStepsTrie, Option.some.injEq] at hrun
    exact hrun ▸ ht
  | cons s rest ih =>
    simp only [runElimStepsTrie] at hrun
    cases hx : execElimStepTrie t guards s with
    | none => rw [hx] at hrun; cases hrun
    | some newRow =>
      rw [hx] at hrun
      exact ih (RowTrie.set trieDepth t nextIdx newRow) (nextIdx + 1)
        (RowTrie.set_allZero ht nextIdx (execElimStepTrie_sound ht hguards hx)) hrun

/-- **Master Fast Trie SLP Soundness Theorem**. -/
theorem eval_targets_eq_zero_of_fastSlpTargetsOk {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} {initRows : List LinRow} {guards : List FPoly}
    {steps : List ElimStep} {targets : List (ℕ × LinRow)}
    (hinit : ∀ r ∈ initRows, linEval c h r = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hok : fastSlpTargetsOk initRows guards steps targets = true) :
    ∀ t ∈ targets, linEval c h t.2 = 0 := by
  unfold fastSlpTargetsOk at hok
  dsimp only at hok
  cases hrun : runElimStepsTrie guards
      (RowTrie.ofListAux trieDepth .empty 0 initRows).1
      (RowTrie.ofListAux trieDepth .empty 0 initRows).2 steps with
  | none => rw [hrun] at hok; cases hok
  | some finalT =>
    rw [hrun] at hok
    have hall := runElimStepsTrie_sound hguards steps _ finalT _
      (RowTrie.ofListAux_allZero (t := .empty) trivial hinit) hrun
    intro p hp
    have hbeq := (List.all_eq_true.mp hok) p hp
    rw [← linEval_of_linBeq hbeq c h]
    exact RowTrie.get_eq_zero_of_allZero hall p.1

/-! ## 5. Literal-checked SLP steps (`FastStep`) — zero call-by-name thunk blowup -/

/-- SLP step where every derived row is verified against a ground literal `LinRow` before
storing in `RowTrie`, completely eliminating call-by-name thunk accumulation in Lean's kernel. -/
inductive FastStep where
  /-- Checked sparse linear combination: verifies `∑ cof_i * row[idx_i] = res` and stores `res`. -/
  | comb (terms : List (ℕ × FPoly)) (res : LinRow)
  /-- Checked guard division: verifies `g * quot = row[prev]` and stores `quot`. -/
  | divGuard (prev : ℕ) (guardIdx : ℕ) (quot : LinRow)
  /-- Checked integer division: verifies `d * quot = row[prev]` and stores `quot`. -/
  | divInt (prev : ℕ) (d : ℤ) (quot : LinRow)

def execFastStep (t : RowTrie) (guards : List FPoly) : FastStep → Option LinRow
  | .comb terms res =>
    let computed := linSum 32 (terms.map fun p ↦ linScale p.2 (RowTrie.get trieDepth t p.1))
    if linBeq computed res then some res else none
  | .divGuard prev gIdx quot =>
    let g := guards.getD gIdx []
    let rPrev := RowTrie.get trieDepth t prev
    if !fpolyEmpty g && linBeq (linScale g quot) rPrev then some quot else none
  | .divInt prev d quot =>
    let rPrev := RowTrie.get trieDepth t prev
    if !izero d && linBeq (linScale [(d, [])] quot) rPrev then some quot else none

def runFastSteps (guards : List FPoly) : RowTrie → ℕ → List FastStep → Option RowTrie
  | t, _, [] => some t
  | t, nextIdx, s :: rest =>
    match execFastStep t guards s with
    | some newRow => runFastSteps guards (RowTrie.set trieDepth t nextIdx newRow) (nextIdx + 1) rest
    | none => none

def fastCheckedSlpOk (initRows : List LinRow) (guards : List FPoly) (steps : List FastStep)
    (targets : List (ℕ × LinRow)) : Bool :=
  let (t0, n0) := RowTrie.ofListAux trieDepth .empty 0 initRows
  match runFastSteps guards t0 n0 steps with
  | none => false
  | some finalT =>
    targets.all fun p ↦ linBeq (RowTrie.get trieDepth finalT p.1) p.2

private theorem execFastStep_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {t : RowTrie} {guards : List FPoly} {s : FastStep} {newRow : LinRow}
    (ht : t.AllZero c h)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hs : execFastStep t guards s = some newRow) :
    linEval c h newRow = 0 := by
  cases s with
  | comb terms res =>
    simp only [execFastStep] at hs
    split_ifs at hs with hbeq
    · simp only [Option.some.injEq] at hs
      subst hs
      rw [← linEval_of_linBeq hbeq c h, linEval_linSum, List.map_map]
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp_apply, linEval_linScale, RowTrie.get_eq_zero_of_allZero ht, mul_zero]
  | divGuard prev gIdx quot =>
    simp only [execFastStep, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hgn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs
      subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, RowTrie.get_eq_zero_of_allZero ht] at hscaled
      have hg_mem : guards.getD gIdx [] ∈ guards := by
        by_cases hi : gIdx < guards.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        · exfalso
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none] at hgn
          simp [fpolyEmpty] at hgn
      exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt prev d quot =>
    simp only [execFastStep, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hdn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs
      subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, RowTrie.get_eq_zero_of_allZero ht] at hscaled
      have hd_ne : d ≠ 0 := by
        intro h0; subst h0; simp [izero] at hdn
      have hdK : FPoly.eval [(d, [])] c ≠ 0 := by
        simp [FPoly.eval, hd_ne]
      exact (mul_eq_zero.mp hscaled).resolve_left hdK

private theorem runFastSteps_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (steps : List FastStep) (t finalT : RowTrie) (nextIdx : ℕ)
    (ht : t.AllZero c h)
    (hrun : runFastSteps guards t nextIdx steps = some finalT) :
    finalT.AllZero c h := by
  induction steps generalizing t nextIdx with
  | nil =>
    simp only [runFastSteps, Option.some.injEq] at hrun
    exact hrun ▸ ht
  | cons s rest ih =>
    simp only [runFastSteps] at hrun
    cases hx : execFastStep t guards s with
    | none => rw [hx] at hrun; cases hrun
    | some newRow =>
      rw [hx] at hrun
      exact ih (RowTrie.set trieDepth t nextIdx newRow) (nextIdx + 1)
        (RowTrie.set_allZero ht nextIdx (execFastStep_sound ht hguards hx)) hrun

/-- **Master Literal-Checked Fast Trie SLP Soundness Theorem**. -/
theorem eval_targets_eq_zero_of_fastCheckedSlpOk {K : Type*} [Field K] [CharZero K]
    {c h : ℕ → K} {initRows : List LinRow} {guards : List FPoly}
    {steps : List FastStep} {targets : List (ℕ × LinRow)}
    (hinit : ∀ r ∈ initRows, linEval c h r = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hok : fastCheckedSlpOk initRows guards steps targets = true) :
    ∀ t ∈ targets, linEval c h t.2 = 0 := by
  unfold fastCheckedSlpOk at hok
  dsimp only at hok
  cases hrun : runFastSteps guards
      (RowTrie.ofListAux trieDepth .empty 0 initRows).1
      (RowTrie.ofListAux trieDepth .empty 0 initRows).2 steps with
  | none => rw [hrun] at hok; cases hok
  | some finalT =>
    rw [hrun] at hok
    have hall := runFastSteps_sound hguards steps _ finalT _
      (RowTrie.ofListAux_allZero (t := .empty) trivial hinit) hrun
    intro p hp
    have hbeq := (List.all_eq_true.mp hok) p hp
    rw [← linEval_of_linBeq hbeq c h]
    exact RowTrie.get_eq_zero_of_allZero hall p.1

/-- Check that a list of ground literal rows matches a list of `(face, a, b)` specs. -/
def rowsMatchSpecs (rSym : Fin 4 → FPoly) (specs : List (Fin 5 × Fin 26 × Fin 26))
    (lits : List LinRow) : Bool :=
  specs.length == lits.length &&
    (List.zipWith (fun s lit ↦ linBeq (fastSecondJetRow (gradCache rSym) s.1 s.2.1 s.2.2) lit)
      specs lits).all id

theorem linEval_eq_zero_of_rowsMatchSpecs {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    {specs : List (Fin 5 × Fin 26 × Fin 26)} {lits : List LinRow}
    (hm : rowsMatchSpecs stdRSym specs lits = true) :
    ∀ lit ∈ lits, linEval (extR r) (extH h) lit = 0 := by
  unfold rowsMatchSpecs at hm
  rw [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hlen, hall⟩ := hm
  have hgen : ∀ (ss : List (Fin 5 × Fin 26 × Fin 26)) (ls : List LinRow),
      ss.length = ls.length →
      (List.zipWith (fun s lit ↦ linBeq (fastSecondJetRow (gradCache stdRSym) s.1 s.2.1 s.2.2) lit)
        ss ls).all id = true →
      ∀ lit ∈ ls, linEval (extR r) (extH h) lit = 0 := by
    intro ss
    induction ss with
    | nil =>
      intro ls hl _ lit hlit
      cases ls with
      | nil => cases hlit
      | cons _ _ => simp at hl
    | cons s ss ih =>
      intro ls hl ha lit hlit
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at ha
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | hrest
        · rw [← linEval_of_linBeq ha.1]
          exact linEval_fastSecondJetRow_eq_zero hc s.1 s.2.1 s.2.2
        · exact ih ls (by simpa using hl) ha.2 lit hrest
  exact hgen specs lits hlen hall

/-- Check that a list of ground literal rows matches a list of tangent specs `(face, a, b)`
where `a = b` means `basisInt a` and `a ≠ b` means `basisInt a + basisInt b`. -/
def pairTangentFast (a b : Fin 26) : Fin 26 → ℤ :=
  if a = b then basisInt a else fun x ↦ basisInt a x + basisInt b x

def rowsMatchTangents (rSym : Fin 4 → FPoly) (specs : List (Fin 5 × Fin 26 × Fin 26))
    (lits : List LinRow) : Bool :=
  specs.length == lits.length &&
    (List.zipWith (fun s lit ↦
        linBeq (fastSecondJetRowOfTangent (gradCache rSym) s.1 (pairTangentFast s.2.1 s.2.2)) lit)
      specs lits).all id

theorem linEval_eq_zero_of_rowsMatchTangents {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rSym : Fin 4 → FPoly) (c : ℕ → K) (hr : ∀ i, FPoly.eval (rSym i) c = r i)
    {specs : List (Fin 5 × Fin 26 × Fin 26)} {lits : List LinRow}
    (hm : rowsMatchTangents rSym specs lits = true) :
    ∀ lit ∈ lits, linEval c (extH h) lit = 0 := by
  unfold rowsMatchTangents at hm
  rw [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hlen, hall⟩ := hm
  have hgen : ∀ (ss : List (Fin 5 × Fin 26 × Fin 26)) (ls : List LinRow),
      ss.length = ls.length →
      (List.zipWith (fun s lit ↦
          linBeq (fastSecondJetRowOfTangent (gradCache rSym) s.1 (pairTangentFast s.2.1 s.2.2)) lit)
        ss ls).all id = true →
      ∀ lit ∈ ls, linEval c (extH h) lit = 0 := by
    intro ss
    induction ss with
    | nil =>
      intro ls hl _ lit hlit
      cases ls with
      | nil => cases hlit
      | cons _ _ => simp at hl
    | cons s ss ih =>
      intro ls hl ha lit hlit
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at ha
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | hrest
        · rw [← linEval_of_linBeq ha.1]
          exact linEval_fastSecondJetRowOfTangent_eq_zero hc rSym c hr s.1 _
        · exact ih ls (by simpa using hl) ha.2 lit hrest
  exact hgen specs lits hlen hall

/-! ## 6. O(1) literal-table bilinear second-jet rows (zero thunk recomputation) -/

/-- O(1) lookup of `initBit a` (`Fin 26 → Fin 32`). -/
def initBitFast (a : Fin 26) : Fin 32 :=
  match a.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14
  | 15 => 16 | 16 => 17 | 17 => 18 | 18 => 19 | 19 => 20 | 20 => 21 | 21 => 22
  | 22 => 24 | 23 => 25 | 24 => 26 | _ => 28

theorem initBitFast_eq (a : Fin 26) : initBitFast a = initBit a := by
  revert a; decide +kernel

/-- O(1) removal of bit `j : Fin 5` from `w : Fin 32`. -/
def removeBit4 (w : Fin 32) (j : Fin 5) : Fin 16 :=
  let low := w.val &&& ((1 <<< j.val) - 1)
  let high := (w.val >>> (j.val + 1)) <<< j.val
  ⟨(low ||| high) % 16, Nat.mod_lt _ (by decide)⟩

/-- O(1) literal Segre gradient `g_v` for `stdRSym`. -/
def stdGradLit (v : Fin 16) : FPoly :=
  match v.val with
  | 0 => [(1, [(0, 1), (1, 1), (2, 1), (3, 1)])]
  | 1 => [(1, [(1, 1), (2, 1), (3, 1)])]
  | 2 => [(1, [(0, 1), (2, 1), (3, 1)])]
  | 3 => [(1, [(2, 1), (3, 1)])]
  | 4 => [(1, [(0, 1), (1, 1), (3, 1)])]
  | 5 => [(1, [(1, 1), (3, 1)])]
  | 6 => [(1, [(0, 1), (3, 1)])]
  | 7 => [(1, [(3, 1)])]
  | 8 => [(1, [(0, 1), (1, 1), (2, 1)])]
  | 9 => [(1, [(1, 1), (2, 1)])]
  | 10 => [(1, [(0, 1), (2, 1)])]
  | 11 => [(1, [(2, 1)])]
  | 12 => [(1, [(0, 1), (1, 1)])]
  | 13 => [(1, [(1, 1)])]
  | 14 => [(1, [(0, 1)])]
  | _ => [(1, [])]

/-- O(1) literal `L1(basisInt a, j)` for `stdRSym`. -/
def stdL1Lit (a : Fin 26) (j : Fin 5) : FPoly :=
  let w := initBitFast a
  if (w.val >>> j.val) % 2 == 1 then []
  else pscale (-1, []) (stdGradLit (removeBit4 w j))

/-- O(1) literal `T1(basisInt a, 0)` for `stdRSym`. -/
def stdT1Lit (a : Fin 26) : FPoly :=
  match a.val with
  | 0 => [(1, [(0, 2), (1, 1), (2, 1), (3, 1)]), (1, [(0, 1), (1, 2), (2, 1), (3, 1)]),
          (1, [(0, 1), (1, 1), (2, 2), (3, 1)]), (1, [(0, 1), (1, 1), (2, 1), (3, 2)])]
  | 1 => [(1, [(1, 2), (2, 1), (3, 1)]), (1, [(1, 1), (2, 2), (3, 1)]), (1, [(1, 1), (2, 1), (3, 2)])]
  | 2 => [(1, [(0, 1), (1, 1), (2, 1), (3, 1)]), (1, [(0, 1), (2, 2), (3, 1)]), (1, [(0, 1), (2, 1), (3, 2)])]
  | 3 => [(1, [(2, 2), (3, 1)]), (1, [(2, 1), (3, 2)])]
  | 4 => [(1, [(0, 2), (2, 1), (3, 1)]), (1, [(0, 1), (1, 1), (2, 1), (3, 1)]), (1, [(0, 1), (1, 1), (3, 2)])]
  | 5 => [(1, [(1, 1), (2, 1), (3, 1)]), (1, [(1, 1), (3, 2)])]
  | 6 => [(1, [(0, 1), (2, 1), (3, 1)]), (1, [(0, 1), (3, 2)])]
  | 7 => [(1, [(3, 2)])]
  | 8 => [(1, [(0, 2), (1, 1), (3, 1)]), (1, [(0, 1), (1, 2), (3, 1)]), (1, [(0, 1), (1, 1), (2, 1), (3, 1)])]
  | 9 => [(1, [(1, 2), (3, 1)]), (1, [(1, 1), (2, 1), (3, 1)])]
  | 10 => [(1, [(0, 1), (1, 1), (3, 1)]), (1, [(0, 1), (2, 1), (3, 1)])]
  | 11 => [(1, [(2, 1), (3, 1)])]
  | 12 => [(1, [(0, 2), (3, 1)]), (1, [(0, 1), (1, 1), (3, 1)])]
  | 13 => [(1, [(1, 1), (3, 1)])]
  | 14 => [(1, [(0, 1), (3, 1)])]
  | 15 => [(1, [(0, 2), (1, 1), (2, 1)]), (1, [(0, 1), (1, 2), (2, 1)]), (1, [(0, 1), (1, 1), (2, 2)])]
  | 16 => [(1, [(1, 2), (2, 1)]), (1, [(1, 1), (2, 2)])]
  | 17 => [(1, [(0, 1), (1, 1), (2, 1)]), (1, [(0, 1), (2, 2)])]
  | 18 => [(1, [(2, 2)])]
  | 19 => [(1, [(0, 2), (2, 1)]), (1, [(0, 1), (1, 1), (2, 1)])]
  | 20 => [(1, [(1, 1), (2, 1)])]
  | 21 => [(1, [(0, 1), (2, 1)])]
  | 22 => [(1, [(0, 2), (1, 1)]), (1, [(0, 1), (1, 2)])]
  | 23 => [(1, [(1, 2)])]
  | 24 => [(1, [(0, 1), (1, 1)])]
  | _ => [(1, [(0, 2)])]

private theorem stdGradLit_ok : ∀ v : Fin 16, pbeq (stdGradLit v) (segreGradSym stdRSym v) = true := by
  decide +kernel

private theorem stdL1Lit_ok :
    ∀ (a : Fin 26) (j : Fin 5), pbeq (stdL1Lit a j) (L1Fast (gradCache stdRSym) (basisInt a) j) = true := by
  decide +kernel

private theorem stdT1Lit_ok :
    ∀ a : Fin 26, pbeq (stdT1Lit a)
      (T1Fast0 (gradCache stdRSym) (basisInt a) (Vec5.ofFn (L1Fast (gradCache stdRSym) (basisInt a)))) = true := by
  decide +kernel

/-- O(1) literal `z1(basisInt a, t1?, w)` for `stdRSym`. -/
def z1StdLit (a : Fin 26) (t1Flag : Bool) (w : Fin 32) : FPoly :=
  if w.val == (initBitFast a).val then [(1, [])]
  else if w.val == 31 then (if t1Flag then stdT1Lit a else [])
  else match w.val with
    | 30 => stdL1Lit a 0
    | 29 => stdL1Lit a 1
    | 27 => stdL1Lit a 2
    | 23 => stdL1Lit a 3
    | 15 => stdL1Lit a 4
    | _ => []

private theorem eval_z1StdLit {K : Type*} [CommRing K] (r : Fin 4 → K)
    (a : Fin 26) (t1Flag : Bool) (w : Fin 32) :
    FPoly.eval (z1StdLit a t1Flag w) (extR r) =
      z1Val r (fun x ↦ (basisInt a x : K))
        (if t1Flag then T1 r (fun x ↦ (basisInt a x : K)) 0 else 0) w := by
  have hrf : (fun m : Fin 4 ↦ FPoly.eval (stdRSym m) (extR r)) = r := funext (eval_stdRSym r)
  have hl1 : ∀ j : Fin 5, FPoly.eval (stdL1Lit a j) (extR r) = L1 r (fun x ↦ (basisInt a x : K)) j := by
    intro j
    rw [eq_of_pbeq (stdL1Lit_ok a j), eval_L1Fast, hrf]
  have ht1 : FPoly.eval (stdT1Lit a) (extR r) = T1 r (fun x ↦ (basisInt a x : K)) 0 := by
    rw [eq_of_pbeq (stdT1Lit_ok a), eval_T1Fast0, hrf]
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
      have hba : b ≠ a := by
        intro h; subst h; exact hwa ((hinit_case w).mpr ho)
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
      rw [hw_not_w4.2]
      rfl
    | none =>
      by_cases hw31 : w = 31
      · subst hw31
        simp only [ite_true]
        cases t1Flag <;> simp [ht1]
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

/-- O(1)-lookup bilinear second-jet coefficient on upper face `i` for `(a, b)` and pair `(u, v)`. -/
def q2BilinStd (a b : Fin 26) (i : Fin 5) (u v : Fin 16) : FPoly :=
  if a = b then
    let up := pscale (-1, []) (fastPmul (z1StdLit a true (insertBitFast u i true))
                                        (z1StdLit a true (insertBitFast v i true)))
    let lows := (lowRefsFast i).map fun p ↦
      let pr := fastPmul (z1StdLit a false (insertBitFast u p.2 false))
                         (z1StdLit a false (insertBitFast v p.2 false))
      fastPmul (stdGradLit p.1) pr
    padd up (psum 8 lows)
  else
    let u1 := insertBitFast u i true
    let v1 := insertBitFast v i true
    let up := pscale (-1, [])
      (padd (fastPmul (z1StdLit a true u1) (z1StdLit b true v1))
            (fastPmul (z1StdLit b true u1) (z1StdLit a true v1)))
    let lows := (lowRefsFast i).map fun p ↦
      let uj := insertBitFast u p.2 false
      let vj := insertBitFast v p.2 false
      let pr := padd (fastPmul (z1StdLit a false uj) (z1StdLit b false vj))
                     (fastPmul (z1StdLit b false uj) (z1StdLit a false vj))
      fastPmul (stdGradLit p.1) pr
    padd up (psum 8 lows)

/-- Ultra-fast O(1)-lookup second-jet `LinRow` for `(face, a, b)` over `stdRSym`. -/
def fastBilinRowStd (face : Fin 5) (a b : Fin 26) : LinRow :=
  pairTriples.filterMap fun p ↦
    let c := padd (q2BilinStd a b face p.2.1 p.2.2)
                  (pscale (-1, []) (q2BilinStd a b 0 p.2.1 p.2.2))
    if fpolyEmpty c then none else some (p.1.val, c)

private theorem L1_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (j : Fin 5) :
    L1 r (fun x ↦ e1 x + e2 x) j = L1 r e1 j + L1 r e2 j := by
  unfold L1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases initIdxOpt (insertBit v j false) <;> simp [mul_add]

private theorem z1Val_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K)
    (t1 t2 : K) (w : Fin 32) :
    z1Val r (fun x ↦ e1 x + e2 x) (t1 + t2) w = z1Val r e1 t1 w + z1Val r e2 t2 w := by
  unfold z1Val
  cases initIdxOpt w with
  | some a => rfl
  | none =>
    split_ifs
    · rfl
    · exact L1_add r e1 e2 (missBit w)

private theorem T1_add {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (i : Fin 5) :
    T1 r (fun x ↦ e1 x + e2 x) i = T1 r e1 i + T1 r e2 i := by
  unfold T1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hz := z1Val_add r e1 e2 0 0 (insertBit v i true)
  rw [add_zero] at hz
  rw [hz, mul_add]

private theorem eval_q2BilinStd {K : Type*} [CommRing K] (r : Fin 4 → K) (h : Fin 120 → K)
    (a b : Fin 26) (i : Fin 5) :
    ∑ k : Fin 120, FPoly.eval (q2BilinStd a b i (pairOf k).1 (pairOf k).2) (extR r) * h k =
      if a = b then Q2 r h (fun x ↦ (basisInt a x : K)) i
      else Q2 r h (fun x ↦ (basisInt a x : K) + (basisInt b x : K)) i -
           Q2 r h (fun x ↦ (basisInt a x : K)) i -
           Q2 r h (fun x ↦ (basisInt b x : K)) i := by
  have hrf : (fun m : Fin 4 ↦ FPoly.eval (stdRSym m) (extR r)) = r := funext (eval_stdRSym r)
  have hgrad : ∀ v : Fin 16, FPoly.eval (stdGradLit v) (extR r) = segreGrad r v := fun v ↦ by
    rw [eq_of_pbeq (stdGradLit_ok v), eval_segreGradSym, hrf]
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
    intro e
    simp_rw [add_mul, Finset.sum_add_distrib]
    unfold Q2
    have h1 : (∑ k : Fin 120,
        -(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) * h k) =
        -∑ k : Fin 120, h k *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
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
        fun k ↦ sum_lowRefsFast i (fun v j ↦ segreGrad r v *
          (z1Val r e 0 (insertBit (pairOf k).1 j false) *
           z1Val r e 0 (insertBit (pairOf k).2 j false)))
      simp_rw [hlow_k, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold z2Val
      cases initIdxOpt (insertBit v i true) with
      | some _ => simp
      | none =>
        split_ifs
        · simp
        · unfold B2
          simp only [mul_neg, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  split_ifs with hab
  · subst hab
    rw [hQ2_expand ea]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    unfold q2BilinStd
    simp only [ite_true, eval_padd, eval_pscale, eval_fastPmul, eval_psum, List.map_map,
      insertBitFast_eq, eval_z1StdLit, FMono.eval_nil, Int.cast_neg, Int.cast_one,
      mul_one, neg_one_mul]
    congr 1
    congr 1
    apply List.map_congr_left
    intro p _
    simp [eval_fastPmul, hgrad, eval_z1StdLit, ea]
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
        insertBitFast_eq, eval_z1StdLit, FMono.eval_nil, Int.cast_neg, Int.cast_one,
        mul_one, neg_one_mul]
      rw [T1_add, z1Val_add, z1Val_add]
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
        intro l
        induction l with
        | nil => simp
        | cons p rest ih =>
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
          have h1 := z1Val_add r ea eb 0 0 (insertBit (pairOf k).1 p.2 false)
          have h2 := z1Val_add r ea eb 0 0 (insertBit (pairOf k).2 p.2 false)
          rw [add_zero] at h1 h2
          rw [h1, h2]
          ring
      have hmap : ((lowRefsFast i).map ((fun q ↦ FPoly.eval q (extR r)) ∘ fun p ↦
            fastPmul (stdGradLit p.1)
              (padd (fastPmul (z1StdLit a false (insertBit (pairOf k).1 p.2 false))
                              (z1StdLit b false (insertBit (pairOf k).2 p.2 false)))
                    (fastPmul (z1StdLit b false (insertBit (pairOf k).1 p.2 false))
                              (z1StdLit a false (insertBit (pairOf k).2 p.2 false)))))).sum =
          ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
            (z1Val r ea 0 (insertBit (pairOf k).1 p.2 false) * z1Val r eb 0 (insertBit (pairOf k).2 p.2 false) +
             z1Val r eb 0 (insertBit (pairOf k).1 p.2 false) * z1Val r ea 0 (insertBit (pairOf k).2 p.2 false))).sum := by
        congr 1
        apply List.map_congr_left
        intro p _
        simp [eval_fastPmul, eval_padd, hgrad, eval_z1StdLit, ea, eb]
      rw [hmap, hlow_diff]
      simp only [ite_true]
      ring
    rw [hcoeff]; ring

theorem linEval_fastBilinRowStd_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (face : Fin 5) (a b : Fin 26) :
    linEval (extR r) (extH h) (fastBilinRowStd face a b) = 0 := by
  unfold fastBilinRowStd
  have hfm : ∀ (l : List (Fin 120 × Fin 16 × Fin 16)) (f : Fin 120 × Fin 16 × Fin 16 → FPoly),
      linEval (extR r) (extH h) (l.filterMap fun p ↦ if fpolyEmpty (f p) then none else some (p.1.val, f p)) =
      (l.map fun p ↦ FPoly.eval (f p) (extR r) * h p.1).sum := by
    intro l f
    induction l with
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
       -FPoly.eval (q2BilinStd a b 0 (pairOf k).1 (pairOf k).2) (extR r)) * h k) =
      (∑ k : Fin 120, FPoly.eval (q2BilinStd a b face (pairOf k).1 (pairOf k).2) (extR r) * h k) -
      (∑ k : Fin 120, FPoly.eval (q2BilinStd a b 0 (pairOf k).1 (pairOf k).2) (extR r) * h k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, eval_q2BilinStd, eval_q2BilinStd]
  split_ifs
  · exact secondJet_eq_zero hc face _
  · have h1 := secondJet_eq_zero hc face (fun x ↦ (basisInt a x : K) + (basisInt b x : K))
    have h2 := secondJet_eq_zero hc face (fun x ↦ (basisInt a x : K))
    have h3 := secondJet_eq_zero hc face (fun x ↦ (basisInt b x : K))
    linear_combination h1 - h2 - h3

/-- Ultra-fast check that ground literal rows match `fastBilinRowStd`. -/
def rowsMatchStd (specs : List (Fin 5 × Fin 26 × Fin 26)) (lits : List LinRow) : Bool :=
  specs.length == lits.length &&
    (List.zipWith (fun s lit ↦ linBeq (fastBilinRowStd s.1 s.2.1 s.2.2) lit) specs lits).all id

theorem linEval_eq_zero_of_rowsMatchStd {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly r h)))
    {specs : List (Fin 5 × Fin 26 × Fin 26)} {lits : List LinRow}
    (hm : rowsMatchStd specs lits = true) :
    ∀ lit ∈ lits, linEval (extR r) (extH h) lit = 0 := by
  unfold rowsMatchStd at hm
  rw [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hlen, hall⟩ := hm
  have hgen : ∀ (ss : List (Fin 5 × Fin 26 × Fin 26)) (ls : List LinRow),
      ss.length = ls.length →
      (List.zipWith (fun s lit ↦ linBeq (fastBilinRowStd s.1 s.2.1 s.2.2) lit) ss ls).all id = true →
      ∀ lit ∈ ls, linEval (extR r) (extH h) lit = 0 := by
    intro ss
    induction ss with
    | nil =>
      intro ls hl _ lit hlit
      cases ls with | nil => cases hlit | cons _ _ => simp at hl
    | cons s ss ih =>
      intro ls hl ha lit hlit
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at ha
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | hrest
        · rw [← linEval_of_linBeq ha.1]
          exact linEval_fastBilinRowStd_eq_zero hc s.1 s.2.1 s.2.2
        · exact ih ls (by simpa using hl) ha.2 lit hrest
  exact hgen specs lits hlen hall

/-! ## 7. Pure-integer O(1) second-jet row generator at `r = (-1, -1, -1, -1)` -/

/-- O(1) integer Segre gradient at `r = (-1, -1, -1, -1)`. -/
def allMinusGradInt (v : Fin 16) : ℤ :=
  match v.val with
  | 0 | 3 | 5 | 6 | 9 | 10 | 12 | 15 => 1
  | _ => -1

/-- O(1) integer `L1(basisInt a, j)` at `r = (-1, -1, -1, -1)`. -/
def allMinusL1Int (a : Fin 26) (j : Fin 5) : ℤ :=
  let w := initBitFast a
  if (w.val >>> j.val) % 2 == 1 then 0 else -allMinusGradInt (removeBit4 w j)

/-- O(1) integer `T1(basisInt a, 0)` at `r = (-1, -1, -1, -1)`. -/
def allMinusT1Int (a : Fin 26) : ℤ :=
  match a.val with
  | 0 => -4
  | 1 | 2 | 4 | 8 | 15 => 3
  | 3 | 5 | 6 | 9 | 10 | 12 | 16 | 17 | 19 | 22 => -2
  | _ => 1

/-- O(1) integer `z1(basisInt a, t1?, w)` at `r = (-1, -1, -1, -1)`. -/
def z1AllMinusInt (a : Fin 26) (t1Flag : Bool) (w : Fin 32) : ℤ :=
  if w.val == (initBitFast a).val then 1
  else if w.val == 31 then (if t1Flag then allMinusT1Int a else 0)
  else match w.val with
    | 30 => allMinusL1Int a 0
    | 29 => allMinusL1Int a 1
    | 27 => allMinusL1Int a 2
    | 23 => allMinusL1Int a 3
    | 15 => allMinusL1Int a 4
    | _ => 0

private def evalAt4Minus (p : FPoly) : ℤ :=
  (p.map fun t ↦ t.1 * (t.2.map fun me ↦ (if me.1 < 4 then (-1 : ℤ) else 0) ^ me.2).prod).sum

private theorem eval_eq_evalAt4Minus {K : Type*} [CommRing K] (p : FPoly) :
    FPoly.eval p (extR (fun _ ↦ (-1 : K))) = (evalAt4Minus p : K) := by
  have hex : ∀ n : ℕ, extR (fun _ ↦ (-1 : K)) n = ((if n < 4 then (-1 : ℤ) else 0 : ℤ) : K) := by
    intro n
    match n with
    | 0 | 1 | 2 | 3 => simp [extR]
    | n + 4 => simp [extR]
  have hm : ∀ m : FMono, FMono.eval m (extR (fun _ ↦ (-1 : K))) =
      ((m.map fun me ↦ (if me.1 < 4 then (-1 : ℤ) else 0) ^ me.2).prod : K) := by
    intro m
    induction m with
    | nil => simp [FMono.eval]
    | cons me rest ih =>
      rw [FMono.eval_cons, List.map_cons, List.prod_cons, Int.cast_mul, ih, hex, Int.cast_pow]
  induction p with
  | nil => simp [evalAt4Minus, FPoly.eval]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [FPoly.eval_cons, evalAt4Minus, List.map_cons, List.sum_cons, Int.cast_add,
      Int.cast_mul, hm, ih]

private theorem evalAt4Minus_stdGradLit :
    ∀ v : Fin 16, evalAt4Minus (stdGradLit v) = allMinusGradInt v := by
  decide +kernel

private theorem evalAt4Minus_z1StdLit :
    ∀ (a : Fin 26) (t1Flag : Bool) (w : Fin 32),
      evalAt4Minus (z1StdLit a t1Flag w) = z1AllMinusInt a t1Flag w := by
  decide +kernel

/-- O(1) pure-integer `Q2` coefficient at `r = (-1, -1, -1, -1)` for `(a, b)` where `a = b`
is `basisInt a` and `a ≠ b` is `basisInt a + basisInt b`. -/
def q2AllMinusInt (a b : Fin 26) (i : Fin 5) (u v : Fin 16) : ℤ :=
  let u1 := insertBitFast u i true
  let v1 := insertBitFast v i true
  let zu := if a = b then z1AllMinusInt a true u1 else z1AllMinusInt a true u1 + z1AllMinusInt b true u1
  let zv := if a = b then z1AllMinusInt a true v1 else z1AllMinusInt a true v1 + z1AllMinusInt b true v1
  let up := -(zu * zv)
  let lows := ((lowRefsFast i).map fun p ↦
    let uj := insertBitFast u p.2 false
    let vj := insertBitFast v p.2 false
    let zuj := if a = b then z1AllMinusInt a false uj else z1AllMinusInt a false uj + z1AllMinusInt b false uj
    let zvj := if a = b then z1AllMinusInt a false vj else z1AllMinusInt a false vj + z1AllMinusInt b false vj
    allMinusGradInt p.1 * (zuj * zvj)).sum
  up + lows

/-- Ultra-fast pure-integer second-jet `LinRow` at `r = (-1, -1, -1, -1)`. -/
def fastAllMinusRow (face : Fin 5) (a b : Fin 26) : LinRow :=
  pairTriples.filterMap fun p ↦
    let c := q2AllMinusInt a b face p.2.1 p.2.2 - q2AllMinusInt a b 0 p.2.1 p.2.2
    if izero c then none else some (p.1.val, [(c, [])])

private theorem eval_q2AllMinusInt {K : Type*} [CommRing K] (h : Fin 120 → K)
    (a b : Fin 26) (i : Fin 5) :
    ∑ k : Fin 120, (q2AllMinusInt a b i (pairOf k).1 (pairOf k).2 : K) * h k =
      Q2 (fun _ ↦ (-1 : K)) h (fun x ↦ (pairTangentFast a b x : K)) i := by
  set r : Fin 4 → K := fun _ ↦ (-1 : K)
  set e : Fin 26 → K := fun x ↦ (pairTangentFast a b x : K)
  have hgrad : ∀ v : Fin 16, (allMinusGradInt v : K) = segreGrad r v := fun v ↦ by
    rw [← evalAt4Minus_stdGradLit v, ← eval_eq_evalAt4Minus, eq_of_pbeq (stdGradLit_ok v),
      eval_segreGradSym]
    congr 1; funext j; exact eval_stdRSym r j
  have hz1 : ∀ (t1Flag : Bool) (w : Fin 32),
      ((if a = b then z1AllMinusInt a t1Flag w else z1AllMinusInt a t1Flag w + z1AllMinusInt b t1Flag w : ℤ) : K) =
        z1Val r e (if t1Flag then T1 r e 0 else 0) w := by
    intro t1Flag w
    have hza : (z1AllMinusInt a t1Flag w : K) =
        z1Val r (fun x ↦ (basisInt a x : K))
          (if t1Flag then T1 r (fun x ↦ (basisInt a x : K)) 0 else 0) w := by
      rw [← evalAt4Minus_z1StdLit a t1Flag w, ← eval_eq_evalAt4Minus, eval_z1StdLit]
    have hzb : (z1AllMinusInt b t1Flag w : K) =
        z1Val r (fun x ↦ (basisInt b x : K))
          (if t1Flag then T1 r (fun x ↦ (basisInt b x : K)) 0 else 0) w := by
      rw [← evalAt4Minus_z1StdLit b t1Flag w, ← eval_eq_evalAt4Minus, eval_z1StdLit]
    by_cases hab : a = b
    · simp only [hab, ite_true]
      have heq : e = fun x ↦ (basisInt b x : K) := by
        funext x; simp [e, pairTangentFast, hab]
      rw [heq]; exact hzb
    · simp only [hab, ite_false]
      have heq : e = fun x ↦ (basisInt a x : K) + (basisInt b x : K) := by
        funext x; simp [e, pairTangentFast, hab]
      rw [heq, Int.cast_add, hza, hzb]
      cases t1Flag
      · have := z1Val_add r (fun x ↦ (basisInt a x : K)) (fun x ↦ (basisInt b x : K)) 0 0 w
        simpa using this.symm
      · simp only [ite_true]
        rw [T1_add, z1Val_add]
  have hterm (k : Fin 120) :
      (q2AllMinusInt a b i (pairOf k).1 (pairOf k).2 : K) =
        -(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) +
        ((lowRefsFast i).map fun p ↦ segreGrad r p.1 *
          (z1Val r e 0 (insertBit (pairOf k).1 p.2 false) *
           z1Val r e 0 (insertBit (pairOf k).2 p.2 false))).sum := by
    unfold q2AllMinusInt
    dsimp only
    rw [Int.cast_add, Int.cast_neg, Int.cast_mul, insertBitFast_eq, insertBitFast_eq,
      hz1 true, hz1 true]
    simp only [ite_true]
    congr 1
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, Int.cast_mul, hgrad, insertBitFast_eq]
    have h1 := hz1 false (insertBit (pairOf k).1 p.2 false)
    have h2 := hz1 false (insertBit (pairOf k).2 p.2 false)
    simp only [Bool.false_eq_true, ite_false] at h1 h2
    rw [h1, h2]
  simp_rw [hterm, add_mul, Finset.sum_add_distrib]
  unfold Q2
  have h1 : (∑ k : Fin 120,
      -(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
        z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) * h k) =
      -∑ k : Fin 120, h k *
        z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
        z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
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
      fun k ↦ sum_lowRefsFast i (fun v j ↦ segreGrad r v *
        (z1Val r e 0 (insertBit (pairOf k).1 j false) *
         z1Val r e 0 (insertBit (pairOf k).2 j false)))
    simp_rw [hlow_k, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold z2Val
    cases initIdxOpt (insertBit v i true) with
    | some _ => simp
    | none =>
      split_ifs
      · simp
      · unfold B2
        simp only [mul_neg, neg_neg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]; ring

theorem linEval_fastAllMinusRow_eq_zero {K : Type*} [Field K] [Infinite K]
    {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ (-1 : K)) h)))
    (face : Fin 5) (a b : Fin 26) :
    linEval (fun _ ↦ (0 : K)) (extH h) (fastAllMinusRow face a b) = 0 := by
  unfold fastAllMinusRow
  have hfm : ∀ (l : List (Fin 120 × Fin 16 × Fin 16)) (f : Fin 120 × Fin 16 × Fin 16 → ℤ),
      linEval (fun _ ↦ (0 : K)) (extH h)
        (l.filterMap fun p ↦ if izero (f p) then none else some (p.1.val, [(f p, [])])) =
      (l.map fun p ↦ (f p : K) * h p.1).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs with hz
      · simp [eq_zero_of_izero hz, ih]
      · simp [linEval_cons, FPoly.eval, FMono.eval, extH, ih]
  rw [hfm, sum_pairTriples]
  have hsplit : (∑ k : Fin 120,
      ((q2AllMinusInt a b face (pairOf k).1 (pairOf k).2 - q2AllMinusInt a b 0 (pairOf k).1 (pairOf k).2 : ℤ) : K) * h k) =
      (∑ k : Fin 120, (q2AllMinusInt a b face (pairOf k).1 (pairOf k).2 : K) * h k) -
      (∑ k : Fin 120, (q2AllMinusInt a b 0 (pairOf k).1 (pairOf k).2 : K) * h k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsplit, eval_q2AllMinusInt, eval_q2AllMinusInt]
  exact secondJet_eq_zero hc face _

/-- Ultra-fast pure-integer check that ground literal rows match `fastAllMinusRow`. -/
def rowsMatchAllMinus (specs : List (Fin 5 × Fin 26 × Fin 26)) (lits : List LinRow) : Bool :=
  specs.length == lits.length &&
    (List.zipWith (fun s lit ↦ linBeq (fastAllMinusRow s.1 s.2.1 s.2.2) lit) specs lits).all id

theorem linEval_eq_zero_of_rowsMatchAllMinus {K : Type*} [Field K] [Infinite K]
    {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ (-1 : K)) h)))
    {specs : List (Fin 5 × Fin 26 × Fin 26)} {lits : List LinRow}
    (hm : rowsMatchAllMinus specs lits = true) :
    ∀ lit ∈ lits, linEval (fun _ ↦ (0 : K)) (extH h) lit = 0 := by
  unfold rowsMatchAllMinus at hm
  rw [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hlen, hall⟩ := hm
  have hgen : ∀ (ss : List (Fin 5 × Fin 26 × Fin 26)) (ls : List LinRow),
      ss.length = ls.length →
      (List.zipWith (fun s lit ↦ linBeq (fastAllMinusRow s.1 s.2.1 s.2.2) lit) ss ls).all id = true →
      ∀ lit ∈ ls, linEval (fun _ ↦ (0 : K)) (extH h) lit = 0 := by
    intro ss
    induction ss with
    | nil =>
      intro ls hl _ lit hlit
      cases ls with | nil => cases hlit | cons _ _ => simp at hl
    | cons s ss ih =>
      intro ls hl ha lit hlit
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at ha
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | hrest
        · rw [← linEval_of_linBeq ha.1]
          exact linEval_fastAllMinusRow_eq_zero hc s.1 s.2.1 s.2.2
        · exact ih ls (by simpa using hl) ha.2 lit hrest
  exact hgen specs lits hlen hall

end IntegrableSystems.BHCC.QuadricCert.Torus
