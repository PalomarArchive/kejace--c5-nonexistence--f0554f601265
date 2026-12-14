module

public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.FastJet

/-!
# Ultra-fast primitive-`Nat` second-jet & SLP verifier (`UltraSLP`)

Eliminates ALL unary `Nat.casesOn` pattern matches and `Fin` proof-term allocations inside the
hot loops of `secondJetRowFast` and `rowAnnihilatesKnownFast`:
* `pairOfNat`: 4-level `Nat.blt` binary search (`O(1)` primitive ops);
* `insertBitNat`: pure `Nat.beq` / `Nat.div` / `Nat.mod` (no `Fin` proofs);
* `BasisZ1`: precomputed once per `(Z, a)`, looked up with `Nat.beq`/`Nat.blt` (no `match`);
* `rowAnnihilatesKnownUltra`: decodes `row` once via `pairOfNat`, checks literal `[0..15]`;
* `chartSLPOkUltra`: proves `h = hKnown Z r a κ` in seconds per chart.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroCharts

open Cube MvPolynomial Function ConstantGradient
  CubeType.TropicalCross CubeType.JetCert IntegrableSystems.BHCC.QuadricCert

/-! ## 1. Pure primitive-`Nat` O(1) helpers (zero unary `match`) -/

/-- 4-level `Nat.blt` binary search computing `(u, v) = pairOf k` in 4 primitive ops. -/
def pairOfNat (k : ℕ) : ℕ × ℕ :=
  if Nat.blt k 75 then
    if Nat.blt k 42 then
      if Nat.blt k 15 then (0, k + 1)
      else if Nat.blt k 29 then (1, k - 13)
      else (2, k - 26)
    else
      if Nat.blt k 54 then (3, k - 38)
      else if Nat.blt k 65 then (4, k - 49)
      else (5, k - 59)
  else
    if Nat.blt k 105 then
      if Nat.blt k 84 then (6, k - 68)
      else if Nat.blt k 92 then (7, k - 76)
      else if Nat.blt k 99 then (8, k - 83)
      else (9, k - 89)
    else
      if Nat.blt k 114 then
        if Nat.blt k 110 then (10, k - 94)
        else (11, k - 98)
      else if Nat.blt k 117 then (12, k - 101)
      else if Nat.blt k 119 then (13, k - 103)
      else (14, 15)

theorem pairOfNat_eq (k : Fin 120) :
    pairOfNat k.val = ((pairOf k).1.val, (pairOf k).2.val) := by
  revert k; decide +kernel

/-- Pure primitive-`Nat` bit insertion (no `Fin`, no `match`, no `% 32`). -/
def insertBitNat (n i : ℕ) (b : Bool) : ℕ :=
  let bit := if b then 1 else 0
  if Nat.beq i 0 then n * 2 + bit
  else if Nat.beq i 1 then (n / 2) * 4 + bit * 2 + n % 2
  else if Nat.beq i 2 then (n / 4) * 8 + bit * 4 + n % 4
  else if Nat.beq i 3 then (n / 8) * 16 + bit * 8 + n % 8
  else n + bit * 16

theorem insertBitNat_eq (v : Fin 16) (i : Fin 5) (b : Bool) :
    insertBitNat v.val i.val b = (insertBit v i b).val := by
  revert v i b; decide +kernel

/-- Pure primitive-`Nat` `inS` predicate. -/
def inSNat (b0 b1 b2 b3 : Bool) (v : ℕ) : Bool :=
  (!b0 || Nat.beq (v % 2) 1) &&
  (!b1 || Nat.beq ((v / 2) % 2) 1) &&
  (!b2 || Nat.beq ((v / 4) % 2) 1) &&
  (!b3 || Nat.beq (v / 8) 1)

theorem inSNat_eq (Z : Fin 4 → Bool) (v : Fin 16) :
    inSNat (Z 0) (Z 1) (Z 2) (Z 3) v.val = inS Z v := by
  rw [← inSFast_eq]
  rfl

/-- Pure primitive-`Nat` single-monomial Segre gradient. -/
def segreGradNat (b0 b1 b2 b3 : Bool) (v : ℕ) : FPoly :=
  if inSNat b0 b1 b2 b3 v then
    let m3 : FMono := if Nat.beq (v / 8) 1 then [] else [(3, 1)]
    let m2 : FMono := if Nat.beq ((v / 4) % 2) 1 then m3 else (2, 1) :: m3
    let m1 : FMono := if Nat.beq ((v / 2) % 2) 1 then m2 else (1, 1) :: m2
    let m0 : FMono := if Nat.beq (v % 2) 1 then m1 else (0, 1) :: m1
    [(1, m0)]
  else []

theorem segreGradNat_eq (Z : Fin 4 → Bool) (v : Fin 16) :
    segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) v.val = segreGradZFast Z v := rfl

/-! ## 2. Ultra-fast precomputed `BasisZ1` and `secondJetRowUltra` -/

/-- Precomputed first-order basis tangent values `(wa, L1_0..4, T1_0)`. -/
structure BasisZ1 where
  w : ℕ
  l0 : FPoly
  l1 : FPoly
  l2 : FPoly
  l3 : FPoly
  l4 : FPoly
  t1 : FPoly

def mkBasisZ1 (Z : Fin 4 → Bool) (a : Fin 26) : BasisZ1 :=
  ⟨(initBitFast a).val,
   l1BasisFast Z a 0, l1BasisFast Z a 1, l1BasisFast Z a 2,
   l1BasisFast Z a 3, l1BasisFast Z a 4, t1BasisFast Z a⟩

/-- Pure `Nat.beq`/`Nat.blt` lookup (ZERO unary `Nat.casesOn`!). -/
def BasisZ1.get (bz : BasisZ1) (useT1 : Bool) (n : ℕ) : FPoly :=
  if Nat.beq n bz.w then [(1, [])]
  else if Nat.blt n 15 then []
  else if Nat.beq n 31 then (if useT1 then bz.t1 else [])
  else if Nat.beq n 30 then bz.l0
  else if Nat.beq n 29 then bz.l1
  else if Nat.beq n 27 then bz.l2
  else if Nat.beq n 23 then bz.l3
  else if Nat.beq n 15 then bz.l4
  else []

theorem BasisZ1.get_eq (Z : Fin 4 → Bool) (a : Fin 26) (useT1 : Bool) (w : Fin 32) :
    (mkBasisZ1 Z a).get useT1 w.val =
      z1BasisFast Z a (if useT1 then t1BasisFast Z a else []) w := by
  unfold BasisZ1.get mkBasisZ1 z1BasisFast
  dsimp only
  by_cases heq : Nat.beq w.val (initBitFast a).val = true
  · simp [heq]
  · simp only [heq, Bool.false_eq_true, ite_false]
    rcases w with ⟨n, hn⟩
    dsimp only
    interval_cases n <;> simp

/-- Precomputed list of `(g_v, j)` for nonzero weight-3 lower refs on upper face `i`. -/
def w3LowRefsActive (b0 b1 b2 b3 : Bool) (i : ℕ) : List (FPoly × ℕ) :=
  let refs : List (ℕ × ℕ) :=
    if Nat.beq i 0 then [(14, 1), (13, 2), (11, 3), (7, 4)]
    else if Nat.beq i 1 then [(14, 0), (13, 2), (11, 3), (7, 4)]
    else if Nat.beq i 2 then [(14, 0), (13, 1), (11, 3), (7, 4)]
    else if Nat.beq i 3 then [(14, 0), (13, 1), (11, 2), (7, 4)]
    else [(14, 0), (13, 1), (11, 2), (7, 3)]
  refs.filterMap fun p ↦
    let g := segreGradNat b0 b1 b2 b3 p.1
    if fpolyEmpty g then none else some (g, p.2)

def _p_ZeroCharts_UltraSLP_lazyMul (p : FPoly) (q : Unit → FPoly) : FPoly :=
  if fpolyEmpty p then []
  else
    let qv := q ()
    if fpolyEmpty qv then [] else pmul p qv

/-- Ultra-fast `q2` coefficient for a pair `(u, v)` on upper face `i`, using precomputed `BasisZ1`
and pre-filtered active weight-3 refs `refs`. -/
def q2CoeffUltra (same : Bool) (bza bzb : BasisZ1) (i : ℕ) (refs : List (FPoly × ℕ))
    (u v : ℕ) : FPoly :=
  let ui := insertBitNat u i true
  let vi := insertBitNat v i true
  let upProd :=
    if same then
      _p_ZeroCharts_UltraSLP_lazyMul (bza.get true ui) fun _ ↦ bza.get true vi
    else
      padd (_p_ZeroCharts_UltraSLP_lazyMul (bza.get true ui) fun _ ↦ bzb.get true vi)
           (_p_ZeroCharts_UltraSLP_lazyMul (bzb.get true ui) fun _ ↦ bza.get true vi)
  let upTerm := if fpolyEmpty upProd then [] else pscale (-1, []) upProd
  let lowSum := refs.foldl (fun acc ref ↦
    let uj := insertBitNat u ref.2 false
    let vj := insertBitNat v ref.2 false
    let prod :=
      if same then
        _p_ZeroCharts_UltraSLP_lazyMul (bza.get false uj) fun _ ↦ bza.get false vj
      else
        padd (_p_ZeroCharts_UltraSLP_lazyMul (bza.get false uj) fun _ ↦ bzb.get false vj)
             (_p_ZeroCharts_UltraSLP_lazyMul (bzb.get false uj) fun _ ↦ bza.get false vj)
    if fpolyEmpty prod then acc else padd acc (pmul ref.1 prod)) []
  if fpolyEmpty lowSum then upTerm else padd upTerm lowSum

/-- Literal list of all 120 `(k, u, v)` as raw `ℕ × ℕ × ℕ` (zero runtime `map` overhead!). -/
def allPairsNat : List (ℕ × ℕ × ℕ) := [
  (0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 0, 5), (5, 0, 6), (6, 0, 7), (7, 0, 8),
  (8, 0, 9), (9, 0, 10), (10, 0, 11), (11, 0, 12), (12, 0, 13), (13, 0, 14), (14, 0, 15), (15, 1, 2),
  (16, 1, 3), (17, 1, 4), (18, 1, 5), (19, 1, 6), (20, 1, 7), (21, 1, 8), (22, 1, 9), (23, 1, 10),
  (24, 1, 11), (25, 1, 12), (26, 1, 13), (27, 1, 14), (28, 1, 15), (29, 2, 3), (30, 2, 4), (31, 2, 5),
  (32, 2, 6), (33, 2, 7), (34, 2, 8), (35, 2, 9), (36, 2, 10), (37, 2, 11), (38, 2, 12), (39, 2, 13),
  (40, 2, 14), (41, 2, 15), (42, 3, 4), (43, 3, 5), (44, 3, 6), (45, 3, 7), (46, 3, 8), (47, 3, 9),
  (48, 3, 10), (49, 3, 11), (50, 3, 12), (51, 3, 13), (52, 3, 14), (53, 3, 15), (54, 4, 5), (55, 4, 6),
  (56, 4, 7), (57, 4, 8), (58, 4, 9), (59, 4, 10), (60, 4, 11), (61, 4, 12), (62, 4, 13), (63, 4, 14),
  (64, 4, 15), (65, 5, 6), (66, 5, 7), (67, 5, 8), (68, 5, 9), (69, 5, 10), (70, 5, 11), (71, 5, 12),
  (72, 5, 13), (73, 5, 14), (74, 5, 15), (75, 6, 7), (76, 6, 8), (77, 6, 9), (78, 6, 10), (79, 6, 11),
  (80, 6, 12), (81, 6, 13), (82, 6, 14), (83, 6, 15), (84, 7, 8), (85, 7, 9), (86, 7, 10), (87, 7, 11),
  (88, 7, 12), (89, 7, 13), (90, 7, 14), (91, 7, 15), (92, 8, 9), (93, 8, 10), (94, 8, 11), (95, 8, 12),
  (96, 8, 13), (97, 8, 14), (98, 8, 15), (99, 9, 10), (100, 9, 11), (101, 9, 12), (102, 9, 13), (103, 9, 14),
  (104, 9, 15), (105, 10, 11), (106, 10, 12), (107, 10, 13), (108, 10, 14), (109, 10, 15), (110, 11, 12), (111, 11, 13),
  (112, 11, 14), (113, 11, 15), (114, 12, 13), (115, 12, 14), (116, 12, 15), (117, 13, 14), (118, 13, 15), (119, 14, 15)
]

private theorem allPairsNat_eq :
    allPairsNat = allPairsFast.map fun item ↦ (item.1.val, item.2.1.val, item.2.2.val) := by
  decide +kernel

/-- Ultra-fast second-jet row generator using zero `match` / zero `Fin` in the inner loop! -/
def secondJetRowUltra (Z : Fin 4 → Bool) (face : Fin 5) (a b : Fin 26) : LinRow :=
  let b0 := Z 0; let b1 := Z 1; let b2 := Z 2; let b3 := Z 3
  let same := a == b
  let bza := mkBasisZ1 Z a
  let bzb := if same then bza else mkBasisZ1 Z b
  let refsF := w3LowRefsActive b0 b1 b2 b3 face.val
  let refs0 := w3LowRefsActive b0 b1 b2 b3 0
  allPairsNat.filterMap fun item ↦
    let k := item.1; let u := item.2.1; let v := item.2.2
    let cf := q2CoeffUltra same bza bzb face.val refsF u v
    let c0 := q2CoeffUltra same bza bzb 0 refs0 u v
    let c := if fpolyEmpty c0 then cf
             else if fpolyEmpty cf then pscale (-1, []) c0
             else padd cf (pscale (-1, []) c0)
    if fpolyEmpty c then none else some (k, c)

private theorem eval_lazyMul {K : Type*} [CommRing K] (p : FPoly) (q : Unit → FPoly) (c : ℕ → K) :
    FPoly.eval (_p_ZeroCharts_UltraSLP_lazyMul p q) c = FPoly.eval p c * FPoly.eval (q ()) c := by
  unfold _p_ZeroCharts_UltraSLP_lazyMul
  dsimp only
  by_cases h1 : fpolyEmpty p = true
  · simp [h1, eval_eq_zero_of_fpolyEmpty h1 c]
  · simp only [h1]
    by_cases h2 : fpolyEmpty (q ()) = true
    · simp [h2, eval_eq_zero_of_fpolyEmpty h2 c]
    · simp only [h2]
      exact eval_pmul p (q ()) c

private theorem eval_q2CoeffUltra {K : Type*} [CommRing K] (Z : Fin 4 → Bool)
    {r : Fin 4 → K} (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (a b : Fin 26) (i : Fin 5) (u v : Fin 16) :
    let bza := mkBasisZ1 Z a
    let bzb := if a == b then bza else mkBasisZ1 Z b
    let ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
    let eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
    FPoly.eval (q2CoeffUltra (a == b) bza bzb i.val
        (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) i.val) u.val v.val) (extR r) =
      if a = b then
        -(z1Val r ea (T1 r ea 0) (insertBit u i true) *
          z1Val r ea (T1 r ea 0) (insertBit v i true)) +
        ((w3LowRefs i).map fun ref ↦
          segreGrad r ref.1 *
            (z1Val r ea 0 (insertBit u ref.2 false) *
             z1Val r ea 0 (insertBit v ref.2 false))).sum
      else
        -(z1Val r ea (T1 r ea 0) (insertBit u i true) *
          z1Val r eb (T1 r eb 0) (insertBit v i true) +
          z1Val r eb (T1 r eb 0) (insertBit u i true) *
          z1Val r ea (T1 r ea 0) (insertBit v i true)) +
        ((w3LowRefs i).map fun ref ↦
          segreGrad r ref.1 *
            (z1Val r ea 0 (insertBit u ref.2 false) *
             z1Val r eb 0 (insertBit v ref.2 false) +
             z1Val r eb 0 (insertBit u ref.2 false) *
             z1Val r ea 0 (insertBit v ref.2 false))).sum := by
  dsimp only
  set ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
  set eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
  have hget_a_t1 : ∀ w : Fin 32,
      FPoly.eval ((mkBasisZ1 Z a).get true w.val) (extR r) = z1Val r ea (T1 r ea 0) w := by
    intro w
    rw [BasisZ1.get_eq]
    simp only [ite_true]
    rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl a,
      eval_t1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl a]
  have hget_b_t1 : ∀ w : Fin 32,
      FPoly.eval ((mkBasisZ1 Z b).get true w.val) (extR r) =
        z1Val r eb (T1 r eb 0) w := by
    intro w
    rw [BasisZ1.get_eq]
    simp only [ite_true]
    rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b,
      eval_t1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b]
  have hget_a_0 : ∀ w : Fin 32,
      FPoly.eval ((mkBasisZ1 Z a).get false w.val) (extR r) = z1Val r ea 0 w := by
    intro w
    rw [BasisZ1.get_eq]
    simp only [Bool.false_eq_true, ite_false]
    rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl a]
    rfl
  have hget_b_0 : ∀ w : Fin 32,
      FPoly.eval ((mkBasisZ1 Z b).get false w.val) (extR r) =
        z1Val r eb 0 w := by
    intro w
    rw [BasisZ1.get_eq]
    simp only [Bool.false_eq_true, ite_false]
    rw [eval_z1BasisFast Z hZ0 (extR r) rfl rfl rfl rfl b]
    rfl
  have hfold : ∀ (l : List (FPoly × ℕ)) (f : FPoly × ℕ → FPoly) (acc : FPoly),
      FPoly.eval (l.foldl (fun s ref ↦
        let p := f ref; if fpolyEmpty p then s else padd s (pmul ref.1 p)) acc) (extR r) =
      FPoly.eval acc (extR r) +
        (l.map fun ref ↦ FPoly.eval ref.1 (extR r) * FPoly.eval (f ref) (extR r)).sum := by
    intro l f
    induction l with
    | nil => intro acc; simp
    | cons ref rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs with he
      · simp [eval_eq_zero_of_fpolyEmpty he (extR r)]
      · rw [eval_padd, eval_pmul]; ring
  have hlow_eq : ∀ (f : ℕ → FPoly),
      ((w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) i.val).map fun ref ↦
        FPoly.eval ref.1 (extR r) * FPoly.eval (f ref.2) (extR r)).sum =
      ((w3LowRefs i).map fun ref ↦
        segreGrad r ref.1 * FPoly.eval (f ref.2.val) (extR r)).sum := by
    intro f
    have hmatch_refs : w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) i.val =
        (w3LowRefs i).filterMap fun p ↦
          let g := segreGradZFast Z p.1
          if fpolyEmpty g then none else some (g, p.2.val) := by
      unfold w3LowRefsActive w3LowRefs
      fin_cases i <;> rfl
    rw [hmatch_refs]
    induction (w3LowRefs i) with
    | nil => rfl
    | cons ref rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hg : fpolyEmpty (segreGradZFast Z ref.1) = true
      · simp only [hg, ite_true]
        have hg0 : segreGrad r ref.1 = 0 := by
          rw [← eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl ref.1]
          exact eval_eq_zero_of_fpolyEmpty hg (extR r)
        rw [hg0, zero_mul, zero_add, ih]
      · have hgf : fpolyEmpty (segreGradZFast Z ref.1) = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, ih]
        rw [eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl ref.1]
  have hneg_eval : ∀ (p : FPoly),
      FPoly.eval (if fpolyEmpty p then [] else pscale (-1, []) p) (extR r) =
        -FPoly.eval p (extR r) := by
    intro p
    split_ifs with he
    · rw [FPoly.eval_nil, eval_eq_zero_of_fpolyEmpty he (extR r), neg_zero]
    · rw [eval_pscale]; simp [FMono.eval_nil]
  have hadd_low : ∀ (up low : FPoly),
      FPoly.eval (if fpolyEmpty low then up else padd up low) (extR r) =
        FPoly.eval up (extR r) + FPoly.eval low (extR r) := by
    intro up low
    split_ifs with he
    · simp [eval_eq_zero_of_fpolyEmpty he (extR r)]
    · exact eval_padd up low (extR r)
  unfold q2CoeffUltra
  dsimp only
  rw [hadd_low, hneg_eval, hfold, FPoly.eval_nil, zero_add,
    hlow_eq (fun j ↦
      if a == b then
        _p_ZeroCharts_UltraSLP_lazyMul ((mkBasisZ1 Z a).get false (insertBitNat u.val j false))
          fun _ ↦ (mkBasisZ1 Z a).get false (insertBitNat v.val j false)
      else
        padd (_p_ZeroCharts_UltraSLP_lazyMul ((mkBasisZ1 Z a).get false (insertBitNat u.val j false))
          fun _ ↦ (if a == b then mkBasisZ1 Z a else mkBasisZ1 Z b).get false (insertBitNat v.val j false))
        (_p_ZeroCharts_UltraSLP_lazyMul ((if a == b then mkBasisZ1 Z a else mkBasisZ1 Z b).get false (insertBitNat u.val j false))
          fun _ ↦ (mkBasisZ1 Z a).get false (insertBitNat v.val j false)))]
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ite_true, eval_lazyMul, insertBitNat_eq, hget_a_t1]
    congr 2
    apply List.map_congr_left
    intro ref _
    simp only [hget_a_0]
  · have hbf : (a == b) = false := beq_false_of_ne hab
    simp only [hab, hbf, Bool.false_eq_true, ite_false, eval_padd, eval_lazyMul,
      insertBitNat_eq, hget_a_t1, hget_b_t1]
    congr 2
    apply List.map_congr_left
    intro ref _
    simp only [hget_a_0, hget_b_0]

private theorem L1_add_u {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (j : Fin 5) :
    L1 r (fun x ↦ e1 x + e2 x) j = L1 r e1 j + L1 r e2 j := by
  unfold L1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases initIdxOpt (insertBit v j false) <;> simp [mul_add]

private theorem z1Val_add_u {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K)
    (t1 t2 : K) (w : Fin 32) :
    z1Val r (fun x ↦ e1 x + e2 x) (t1 + t2) w = z1Val r e1 t1 w + z1Val r e2 t2 w := by
  unfold z1Val
  cases initIdxOpt w with
  | some a => rfl
  | none => split_ifs <;> simp [L1_add_u]

private theorem T1_add_u {K : Type*} [CommRing K] (r : Fin 4 → K) (e1 e2 : Fin 26 → K) (i : Fin 5) :
    T1 r (fun x ↦ e1 x + e2 x) i = T1 r e1 i + T1 r e2 i := by
  unfold T1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hz := z1Val_add_u r e1 e2 0 0 (insertBit v i true)
  rw [add_zero] at hz
  rw [hz, mul_add]

private theorem w3LowRefs_spec_u (i : Fin 5) (v : Fin 16) (hv : v ≠ 15) :
    (initIdxOpt (insertBit v i true) = none ↔ v ∈ (w3LowRefs i).map Prod.fst) ∧
    (∀ j : Fin 5, (v, j) ∈ w3LowRefs i →
      initIdxOpt (insertBit v i true) = none ∧ insertBit v i true ≠ 31 ∧
      missBit (insertBit v i true) = j) := by
  revert i v hv; decide +kernel

private theorem w3LowRefs_nodup_u (i : Fin 5) : ((w3LowRefs i).map Prod.fst).Nodup := by
  revert i; decide +kernel

private theorem w3LowRefs_sub_u (i : Fin 5) :
    ((w3LowRefs i).map Prod.fst).toFinset ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
  revert i; decide +kernel

private theorem eval_q2CoeffUltra_sum {K : Type*} [CommRing K] (Z : Fin 4 → Bool)
    {r : Fin 4 → K} (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (h : Fin 120 → K)
    (a b : Fin 26) (i : Fin 5) :
    let bza := mkBasisZ1 Z a
    let bzb := if a == b then bza else mkBasisZ1 Z b
    ∑ k : Fin 120, FPoly.eval (q2CoeffUltra (a == b) bza bzb i.val
        (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) i.val) (pairOf k).1.val (pairOf k).2.val) (extR r) * h k =
      if a = b then
        Q2 r h (fun x ↦ (basisInt a x : K)) i
      else
        Q2 r h (fun x ↦ (basisInt a x : K) + (basisInt b x : K)) i -
        Q2 r h (fun x ↦ (basisInt a x : K)) i -
        Q2 r h (fun x ↦ (basisInt b x : K)) i := by
  dsimp only
  set ea : Fin 26 → K := fun x ↦ (basisInt a x : K)
  set eb : Fin 26 → K := fun x ↦ (basisInt b x : K)
  have hQ2_expand : ∀ (e : Fin 26 → K),
      Q2 r h e i =
        ∑ k : Fin 120, (-(z1Val r e (T1 r e 0) (insertBit (pairOf k).1 i true) *
                          z1Val r e (T1 r e 0) (insertBit (pairOf k).2 i true)) +
          ((w3LowRefs i).map fun ref ↦
            segreGrad r ref.1 *
              (z1Val r e 0 (insertBit (pairOf k).1 ref.2 false) *
               z1Val r e 0 (insertBit (pairOf k).2 ref.2 false))).sum) * h k := by
    intro e
    unfold Q2
    have hlin : -(∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * z2Val r h e 0 (insertBit v i true)) =
        ∑ k : Fin 120, ((w3LowRefs i).map fun ref ↦
          segreGrad r ref.1 *
            (z1Val r e 0 (insertBit (pairOf k).1 ref.2 false) *
             z1Val r e 0 (insertBit (pairOf k).2 ref.2 false))).sum * h k := by
      have hlist_eq : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r v * z2Val r h e 0 (insertBit v i true)) =
          ((w3LowRefs i).map fun ref ↦ segreGrad r ref.1 * B2 r h e ref.2).sum := by
        have hw3_mem : ∀ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            v ∉ (w3LowRefs i).map Prod.fst → z2Val r h e 0 (insertBit v i true) = 0 := by
          intro v hv hnot
          have hv15 := Finset.ne_of_mem_erase hv
          unfold z2Val
          cases ho : initIdxOpt (insertBit v i true) with
          | some _ => rfl
          | none => exact absurd ((w3LowRefs_spec_u i v hv15).1.mp ho) hnot
        rw [← Finset.sum_subset (w3LowRefs_sub_u i) (fun v hv hnot ↦ by
          rw [hw3_mem v hv (by simpa using hnot), mul_zero])]
        rw [List.sum_toFinset _ (w3LowRefs_nodup_u i), List.map_map]
        congr 1
        apply List.map_congr_left
        intro ref href
        dsimp only [Function.comp_apply]
        have hv15 : ref.1 ≠ 15 := by
          have hall : ∀ (i : Fin 5) (ref : Fin 16 × Fin 5), ref ∈ w3LowRefs i → ref.1 ≠ 15 := by
            decide +kernel
          exact hall i ref href
        obtain ⟨hn, h31, hm⟩ := (w3LowRefs_spec_u i ref.1 hv15).2 ref.2 href
        simp [z2Val, hn, h31, hm]
      rw [hlist_eq]
      have hswap : ∀ l : List (Fin 16 × Fin 5),
          -(l.map fun ref ↦ segreGrad r ref.1 * B2 r h e ref.2).sum =
          ∑ k : Fin 120, (l.map fun ref ↦
            segreGrad r ref.1 *
              (z1Val r e 0 (insertBit (pairOf k).1 ref.2 false) *
               z1Val r e 0 (insertBit (pairOf k).2 ref.2 false))).sum * h k := by
        intro l
        induction l with
        | nil => simp
        | cons ref rest ih =>
          simp only [List.map_cons, List.sum_cons, neg_add, ih, add_mul, Finset.sum_add_distrib]
          congr 1
          unfold B2
          simp only [mul_neg, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      exact hswap (w3LowRefs i)
    rw [hlin, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [eval_q2CoeffUltra Z hZ0 a b i]
  by_cases hab : a = b
  · subst hab; simp only [ite_true, hQ2_expand, ea]
  · simp only [hab, ite_false]
    rw [hQ2_expand (fun x ↦ ea x + eb x), hQ2_expand ea, hQ2_expand eb,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT := T1_add_u r ea eb 0
    have hz_up1 := z1Val_add_u r ea eb (T1 r ea 0) (T1 r eb 0) (insertBit (pairOf k).1 i true)
    have hz_up2 := z1Val_add_u r ea eb (T1 r ea 0) (T1 r eb 0) (insertBit (pairOf k).2 i true)
    rw [hT, hz_up1, hz_up2]
    have hlow_diff : ∀ l : List (Fin 16 × Fin 5),
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r (fun x ↦ ea x + eb x) 0 (insertBit (pairOf k).2 ref.2 false))).sum -
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r ea 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r ea 0 (insertBit (pairOf k).2 ref.2 false))).sum -
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r eb 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r eb 0 (insertBit (pairOf k).2 ref.2 false))).sum =
        (l.map fun ref ↦ segreGrad r ref.1 *
          (z1Val r ea 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r eb 0 (insertBit (pairOf k).2 ref.2 false) +
           z1Val r eb 0 (insertBit (pairOf k).1 ref.2 false) *
           z1Val r ea 0 (insertBit (pairOf k).2 ref.2 false))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons ref rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := z1Val_add_u r ea eb 0 0 (insertBit (pairOf k).1 ref.2 false)
        have h2 := z1Val_add_u r ea eb 0 0 (insertBit (pairOf k).2 ref.2 false)
        rw [add_zero] at h1 h2
        rw [h1, h2]
        linear_combination ih
    linear_combination (hlow_diff (w3LowRefs i)).symm * h k

theorem linEval_secondJetRowUltra_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hc : Consistent5 (polyFn (quadPoly r h))) (face : Fin 5) (a b : Fin 26) :
    linEval (extR r) (extH h) (secondJetRowUltra Z face a b) = 0 := by
  unfold secondJetRowUltra
  dsimp only
  rw [allPairsNat_eq, allPairsFast_eq, List.map_map]
  set bza := mkBasisZ1 Z a
  set bzb := if a == b then bza else mkBasisZ1 Z b
  set refsF := w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) face.val
  set refs0 := w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 0
  have hfm : ∀ l : List (Fin 120),
      linEval (extR r) (extH h)
        ((l.map fun k ↦ (k.val, (pairOf k).1.val, (pairOf k).2.val)).filterMap fun item ↦
          let cf := q2CoeffUltra (a == b) bza bzb face.val refsF item.2.1 item.2.2
          let c0 := q2CoeffUltra (a == b) bza bzb 0 refs0 item.2.1 item.2.2
          let c := if fpolyEmpty c0 then cf
                   else if fpolyEmpty cf then pscale (-1, []) c0
                   else padd cf (pscale (-1, []) c0)
          if fpolyEmpty c then none else some (item.1, c)) =
      (l.map fun k ↦
        (FPoly.eval (q2CoeffUltra (a == b) bza bzb face.val refsF (pairOf k).1.val (pairOf k).2.val) (extR r) -
         FPoly.eval (q2CoeffUltra (a == b) bza bzb 0 refs0 (pairOf k).1.val (pairOf k).2.val) (extR r)) * h k).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.map_cons, List.filterMap_cons, List.sum_cons]
      set cf := q2CoeffUltra (a == b) bza bzb face.val refsF (pairOf k).1.val (pairOf k).2.val
      set c0 := q2CoeffUltra (a == b) bza bzb 0 refs0 (pairOf k).1.val (pairOf k).2.val
      set c := if fpolyEmpty c0 then cf
               else if fpolyEmpty cf then pscale (-1, []) c0
               else padd cf (pscale (-1, []) c0)
      have hc_eval : FPoly.eval c (extR r) = FPoly.eval cf (extR r) - FPoly.eval c0 (extR r) := by
        dsimp only [c]
        split_ifs with h1 h2
        · simp [eval_eq_zero_of_fpolyEmpty h1]
        · rw [eval_pscale, eval_eq_zero_of_fpolyEmpty h2]; simp [FMono.eval_nil]
        · rw [eval_padd, eval_pscale]; simp [FMono.eval_nil]; ring
      by_cases he : fpolyEmpty c = true
      · simp only [he, ite_true, ih]
        have h0 : FPoly.eval cf (extR r) - FPoly.eval c0 (extR r) = 0 := by
          rw [← hc_eval]; exact eval_eq_zero_of_fpolyEmpty he (extR r)
        rw [h0, zero_mul, zero_add]
      · have hef : fpolyEmpty c = false := Bool.eq_false_iff.mpr he
        simp only [hef, Bool.false_eq_true, ite_false, linEval_cons, ih, hc_eval, extH, Fin.is_lt, dite_true]
  simp only [Function.comp_def]
  rw [hfm]
  have hsum_fin : ((List.finRange 120).map fun k ↦
      (FPoly.eval (q2CoeffUltra (a == b) bza bzb face.val refsF (pairOf k).1.val (pairOf k).2.val) (extR r) -
       FPoly.eval (q2CoeffUltra (a == b) bza bzb 0 refs0 (pairOf k).1.val (pairOf k).2.val) (extR r)) * h k).sum =
      (∑ k : Fin 120, FPoly.eval (q2CoeffUltra (a == b) bza bzb face.val refsF (pairOf k).1.val (pairOf k).2.val) (extR r) * h k) -
      (∑ k : Fin 120, FPoly.eval (q2CoeffUltra (a == b) bza bzb 0 refs0 (pairOf k).1.val (pairOf k).2.val) (extR r) * h k) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange 120), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr (by ext k; simp) fun k _ ↦ by ring
  have h0sum := eval_q2CoeffUltra_sum Z hZ0 h a b 0
  dsimp only [Fin.val_zero] at h0sum
  rw [hsum_fin, eval_q2CoeffUltra_sum Z hZ0 h a b face, h0sum]
  split_ifs
  · exact secondJet_eq_zero hc face _
  · have h1 := secondJet_eq_zero hc face (fun x ↦ (basisInt a x : K) + (basisInt b x : K))
    have h2 := secondJet_eq_zero hc face (fun x ↦ (basisInt a x : K))
    have h3 := secondJet_eq_zero hc face (fun x ↦ (basisInt b x : K))
    linear_combination h1 - h2 - h3

/-! ## 3. Ultra-fast `rowAnnihilatesKnownUltra` (decodes `row` ONCE!) -/

/-- Literal list `[0..15]` (avoids `List.finRange 16` inside kernel!). -/
def _p_ZeroCharts_UltraSLP_verts16Nat : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- Ultra-fast check that `row` annihilates `dirMob` and all `dirOut w` (`w ∉ S`).
Decodes `pairOfNat` ONCE per entry in `row`! -/
def rowAnnihilatesKnownUltra (b0 b1 b2 b3 : Bool) (row : LinRow) : Bool :=
  let decoded := row.map fun t ↦
    let p := pairOfNat t.1
    (p.1, p.2, t.2)
  let mobSum := decoded.foldl (fun acc e ↦
    if inSNat b0 b1 b2 b3 e.1 && inSNat b0 b1 b2 b3 e.2.1 then
      padd acc (pmul e.2.2 (padd (segreGradNat b0 b1 b2 b3 e.1) (segreGradNat b0 b1 b2 b3 e.2.1)))
    else acc) []
  fpolyEmpty mobSum &&
  _p_ZeroCharts_UltraSLP_verts16Nat.all fun w ↦
    if inSNat b0 b1 b2 b3 w then true
    else
      let outSum := decoded.foldl (fun acc e ↦
        if Nat.beq e.1 w then
          let g := segreGradNat b0 b1 b2 b3 e.2.1
          if fpolyEmpty g then acc else padd acc (pmul e.2.2 g)
        else if Nat.beq e.2.1 w then
          let g := segreGradNat b0 b1 b2 b3 e.1
          if fpolyEmpty g then acc else padd acc (pmul e.2.2 g)
        else acc) []
      fpolyEmpty outSum

private theorem eval_foldl_padd {K : Type*} [CommRing K] {α : Type*}
    (l : List α) (f : α → FPoly) (acc : FPoly) (c : ℕ → K) :
    FPoly.eval (l.foldl (fun s x ↦ padd s (f x)) acc) c =
      FPoly.eval acc c + (l.map fun x ↦ FPoly.eval (f x) c).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, eval_padd]
    ring

theorem linEval_hKnown_eq_zero_of_rowAnnihilatesKnownUltra {K : Type*} [CommRing K]
    (Z : Fin 4 → Bool) {r : Fin 4 → K} (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (a : Fin 16 → K) (κ : K) {row : LinRow}
    (hbounds : row.all (fun t ↦ Nat.blt t.1 120) = true)
    (hok : rowAnnihilatesKnownUltra (Z 0) (Z 1) (Z 2) (Z 3) row = true) :
    linEval (extR r) (extH (hKnown Z r a κ)) row = 0 := by
  unfold rowAnnihilatesKnownUltra at hok
  dsimp only at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨hmob, hout⟩
  rw [List.all_eq_true] at hout
  have hlt_row : ∀ t ∈ row, t.1 < 120 := fun t ht ↦ by
    simpa [Nat.blt_eq] using (List.all_eq_true.mp hbounds) t ht
  have hext : extH (hKnown Z r a κ) =
      fun n ↦ (∑ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
        a w * extH (dirOut r w) n) + κ * extH (dirMob Z r) n := by
    funext n
    by_cases hn : n < 120
    · simp only [extH, hn, dite_true]; exact hKnown_eq_sum_dirs Z r a κ ⟨n, hn⟩
    · simp only [extH, hn, dite_false, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hext, linEval_add, linEval_sum, linEval_smul]
  -- 1. dirMob vanishes
  have hmob0 : linEval (extR r) (extH (dirMob Z r)) row = 0 := by
    have hfold_mob : ∀ (l : List (ℕ × FPoly)) (acc : FPoly),
        (∀ t ∈ l, t.1 < 120) →
        FPoly.eval ((l.map fun t ↦ let p := pairOfNat t.1; (p.1, p.2, t.2)).foldl
          (fun acc e ↦
            if inSNat (Z 0) (Z 1) (Z 2) (Z 3) e.1 && inSNat (Z 0) (Z 1) (Z 2) (Z 3) e.2.1 then
              padd acc (pmul e.2.2 (padd (segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.1)
                                         (segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.2.1)))
            else acc) acc) (extR r) =
        FPoly.eval acc (extR r) + linEval (extR r) (extH (dirMob Z r)) l := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons t rest ih =>
        intro acc hlt
        rcases t with ⟨j, p⟩
        have hj : j < 120 := hlt (j, p) (by simp)
        have hrest : ∀ x ∈ rest, x.1 < 120 := fun x hx ↦ hlt x (by simp [hx])
        simp only [List.map_cons, List.foldl_cons, linEval_cons]
        rw [ih _ hrest]
        have hp_eq := pairOfNat_eq ⟨j, hj⟩
        dsimp only at hp_eq ⊢
        rw [hp_eq]
        simp only [extH, hj, dite_true, dirMob, inSNat_eq]
        split_ifs with hin
        · rw [eval_padd, eval_pmul, eval_padd, segreGradNat_eq, segreGradNat_eq,
            eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl,
            eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl]
          ring
        · ring
    have h0 := eval_eq_zero_of_fpolyEmpty hmob (extR r)
    change FPoly.eval ((row.map fun t ↦ let p := pairOfNat t.1; (p.1, p.2, t.2)).foldl
      (fun acc e ↦
        if inSNat (Z 0) (Z 1) (Z 2) (Z 3) e.1 && inSNat (Z 0) (Z 1) (Z 2) (Z 3) e.2.1 then
          padd acc (pmul e.2.2 (padd (segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.1)
                                     (segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.2.1)))
        else acc) []) (extR r) = 0 at h0
    rw [hfold_mob row [] hlt_row, FPoly.eval_nil, zero_add] at h0
    exact h0
  -- 2. dirOut w vanishes for every w ∉ S
  have hout0 : ∀ w ∈ (Finset.univ : Finset (Fin 16)).filter (fun w ↦ !inS Z w),
      linEval (extR r) (fun n ↦ a w * extH (dirOut r w) n) row = 0 := by
    intro w hw
    rw [linEval_smul]
    have hw_out : inS Z w = false := by have := (Finset.mem_filter.mp hw).2; simpa using this
    have hw_nat : inSNat (Z 0) (Z 1) (Z 2) (Z 3) w.val = false := by rw [inSNat_eq, hw_out]
    have hw_mem : w.val ∈ _p_ZeroCharts_UltraSLP_verts16Nat := by
      have hall : ∀ w : Fin 16, w.val ∈ _p_ZeroCharts_UltraSLP_verts16Nat := by decide +kernel
      exact hall w
    have hfw := hout w.val hw_mem
    simp only [hw_nat, Bool.false_eq_true, ite_false] at hfw
    have hfold_out : ∀ (l : List (ℕ × FPoly)) (acc : FPoly),
        (∀ t ∈ l, t.1 < 120) →
        FPoly.eval ((l.map fun t ↦ let p := pairOfNat t.1; (p.1, p.2, t.2)).foldl
          (fun acc e ↦
            if Nat.beq e.1 w.val then
              let g := segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.2.1
              if fpolyEmpty g then acc else padd acc (pmul e.2.2 g)
            else if Nat.beq e.2.1 w.val then
              let g := segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.1
              if fpolyEmpty g then acc else padd acc (pmul e.2.2 g)
            else acc) acc) (extR r) =
        FPoly.eval acc (extR r) + linEval (extR r) (extH (dirOut r w)) l := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons t rest ih =>
        intro acc hlt
        rcases t with ⟨j, p⟩
        have hj : j < 120 := hlt (j, p) (by simp)
        have hrest : ∀ x ∈ rest, x.1 < 120 := fun x hx ↦ hlt x (by simp [hx])
        simp only [List.map_cons, List.foldl_cons, linEval_cons]
        rw [ih _ hrest]
        have hp_eq := pairOfNat_eq ⟨j, hj⟩
        dsimp only at hp_eq ⊢
        rw [hp_eq]
        simp only [extH, hj, dite_true, dirOut]
        by_cases h1 : (pairOf ⟨j, hj⟩).1 = w
        · simp only [h1, Nat.beq_refl, ite_true]
          split_ifs with hg
          · have hg0 : segreGrad r (pairOf ⟨j, hj⟩).2 = 0 := by
              rw [← eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl, ← segreGradNat_eq]
              exact eval_eq_zero_of_fpolyEmpty hg (extR r)
            simp [hg0]
          · rw [eval_padd, eval_pmul, segreGradNat_eq,
              eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl]
            ring
        · have hb1 : Nat.beq (pairOf ⟨j, hj⟩).1.val w.val = false :=
            Bool.eq_false_iff.mpr fun hb ↦ h1 (Fin.ext (Nat.eq_of_beq_eq_true hb))
          simp only [hb1, h1, Bool.false_eq_true, ite_false]
          by_cases h2 : (pairOf ⟨j, hj⟩).2 = w
          · simp only [h2, Nat.beq_refl, ite_true]
            split_ifs with hg
            · have hg0 : segreGrad r (pairOf ⟨j, hj⟩).1 = 0 := by
                rw [← eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl, ← segreGradNat_eq]
                exact eval_eq_zero_of_fpolyEmpty hg (extR r)
              simp [hg0]
            · rw [eval_padd, eval_pmul, segreGradNat_eq,
                eval_segreGradZFast Z hZ0 (extR r) rfl rfl rfl rfl]
              ring
          · have hb2 : Nat.beq (pairOf ⟨j, hj⟩).2.val w.val = false :=
              Bool.eq_false_iff.mpr fun hb ↦ h2 (Fin.ext (Nat.eq_of_beq_eq_true hb))
            simp only [hb2, h2, Bool.false_eq_true, ite_false]
            ring
    have h0 := eval_eq_zero_of_fpolyEmpty hfw (extR r)
    change FPoly.eval ((row.map fun t ↦ let p := pairOfNat t.1; (p.1, p.2, t.2)).foldl
      (fun acc e ↦
        if Nat.beq e.1 w.val then
          let g := segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.2.1
          if fpolyEmpty g then acc else padd acc (pmul e.2.2 g)
        else if Nat.beq e.2.1 w.val then
          let g := segreGradNat (Z 0) (Z 1) (Z 2) (Z 3) e.1
          if fpolyEmpty g then acc else padd acc (pmul e.2.2 g)
        else acc) []) (extR r) = 0 at h0
    rw [hfold_out row [] hlt_row, FPoly.eval_nil, zero_add] at h0
    rw [h0, mul_zero]
  rw [Finset.sum_eq_zero hout0, hmob0, mul_zero, add_zero]

/-! ## 4. Ultra-fast chart SLP checker and soundness (`chartSLPOkUltra`) -/

def checkJetRowsUltra (Z : Fin 4 → Bool) :
    List (Fin 5 × Fin 26 × Fin 26) → List LinRow → Bool
  | [], [] => true
  | s :: rs, row :: rows =>
    row.all (fun t ↦ Nat.blt t.1 120) &&
    linBeq (secondJetRowUltra Z s.1 s.2.1 s.2.2) row &&
    rowAnnihilatesKnownUltra (Z 0) (Z 1) (Z 2) (Z 3) row &&
    checkJetRowsUltra Z rs rows
  | _, _ => false

private theorem linEval_jetRowsUltra_eq_zero {K : Type*} [Field K] [Infinite K]
    (Z : Fin 4 → Bool) {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (hc : Consistent5 (polyFn (quadPoly r h)))
    (a : Fin 16 → K) (κ : K) :
    ∀ (specs : List (Fin 5 × Fin 26 × Fin 26)) (rows : List LinRow),
      checkJetRowsUltra Z specs rows = true →
      ∀ row ∈ rows, linEval (extR r) (extH (fun k ↦ h k - hKnown Z r a κ k)) row = 0
  | [], [], _, _, hmem => by cases hmem
  | [], _ :: _, hok, _, _ => by simp [checkJetRowsUltra] at hok
  | _ :: _, [], hok, _, _ => by simp [checkJetRowsUltra] at hok
  | s :: rs, row :: rows, hok, r', hmem => by
    simp only [checkJetRowsUltra, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hbnd, hbeq⟩, hann⟩, hrest⟩ := hok
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hsub : extH (fun k ↦ h k - hKnown Z r a κ k) =
          fun n ↦ extH h n - extH (hKnown Z r a κ) n := by
        funext n; by_cases hn : n < 120 <;> simp [extH, hn]
      rw [hsub, linEval_sub, ← linEval_of_linBeq hbeq (extR r) (extH h),
        linEval_secondJetRowUltra_eq_zero Z hZ0 hc,
        linEval_hKnown_eq_zero_of_rowAnnihilatesKnownUltra Z hZ0 a κ hbnd hann, sub_self]
    · exact linEval_jetRowsUltra_eq_zero Z hZ0 hc a κ rs rows hrest r' hmem'

def _p_ZeroCharts_UltraSLP_checkTargetsRange : RowTree → List ℕ → ℕ → Bool
  | _, [], n => Nat.beq n 120
  | t, idx :: rest, n =>
    linBeq (t.get idx) [(n, [(1, [])])] && _p_ZeroCharts_UltraSLP_checkTargetsRange t rest (n + 1)

private theorem checkTargetsRange_sound {K : Type*} [CommRing K] {c h : ℕ → K}
    (t : RowTree) (ht : ∀ m, linEval c h (t.get m) = 0) :
    ∀ (l : List ℕ) (n : ℕ),
      _p_ZeroCharts_UltraSLP_checkTargetsRange t l n = true →
      ∀ k : ℕ, n ≤ k → k < 120 → h k = 0
  | [], n, hok, k, hnk, hk => by
    have hn : n = 120 := Nat.eq_of_beq_eq_true hok
    omega
  | idx :: rest, n, hok, k, hnk, hk => by
    simp only [_p_ZeroCharts_UltraSLP_checkTargetsRange, Bool.and_eq_true] at hok
    obtain ⟨hbeq, hrest⟩ := hok
    by_cases heq : k = n
    · subst heq
      have hz := linEval_of_linBeq hbeq c h
      rw [ht idx] at hz
      symm at hz
      simp only [linEval_cons, linEval_nil, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_nil,
        Int.cast_one, mul_one, add_zero, one_mul] at hz
      exact hz
    · exact checkTargetsRange_sound t ht rest (n + 1) hrest k (by omega) hk

/-- Ultra-fast pure-kernel chart SLP verifier. -/
def chartSLPOkUltra (Z : Fin 4 → Bool) (axis : Fin 4)
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (jetRowsLit : List LinRow)
    (steps : List ElimStepChecked) (targetRowIdxs : List ℕ) : Bool :=
  let initRows := gaugeRowsFast Z axis ++ jetRowsLit
  let (t0, nextIdx) := RowTree.ofListAux .leaf 0 initRows
  checkJetRowsUltra Z rowSpecs jetRowsLit &&
  match runElimStepsChecked (chartGuards Z axis) t0 nextIdx steps with
  | none => false
  | some finalT => _p_ZeroCharts_UltraSLP_checkTargetsRange finalT targetRowIdxs 0

private theorem execElimStepUltra_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {t : RowTree} {guards : List FPoly} {s : ElimStepChecked} {newRow : LinRow}
    (ht : ∀ m, linEval c h (t.get m) = 0)
    (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0)
    (hs : execElimStepChecked t guards s = some newRow) :
    linEval c h newRow = 0 := by
  cases s with
  | comb terms out =>
    simp only [execElimStepChecked] at hs
    split_ifs at hs with hbeq
    · simp only [Option.some.injEq] at hs; subst hs
      rw [← linEval_of_linBeq hbeq c h, linEval_linSum, List.map_map]
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp_apply, linEval_linScale, ht, mul_zero]
  | divGuard prev gIdx out =>
    simp only [execElimStepChecked, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hgn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, ht] at hscaled
      have hg_mem : guards.getD gIdx [] ∈ guards := by
        by_cases hi : gIdx < guards.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        · exfalso
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none] at hgn
          simp [fpolyEmpty] at hgn
      exact (mul_eq_zero.mp hscaled).resolve_left (hguards _ hg_mem)
  | divInt prev d out =>
    simp only [execElimStepChecked, Bool.and_eq_true, Bool.not_eq_true'] at hs
    split_ifs at hs with hc
    · obtain ⟨hdn, hbeq⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      have hscaled := linEval_of_linBeq hbeq c h
      rw [linEval_linScale, ht] at hscaled
      have hd_ne : d ≠ 0 := by intro h0; subst h0; simp [izero] at hdn
      have hdK : FPoly.eval [(d, [])] c ≠ 0 := by simp [FPoly.eval, hd_ne]
      exact (mul_eq_zero.mp hscaled).resolve_left hdK

private theorem runElimStepsUltra_sound {K : Type*} [Field K] [CharZero K] {c h : ℕ → K}
    {guards : List FPoly} (hguards : ∀ g ∈ guards, FPoly.eval g c ≠ 0) :
    ∀ (steps : List ElimStepChecked) (t finalT : RowTree) (nextIdx : ℕ),
      (∀ m, linEval c h (t.get m) = 0) →
      runElimStepsChecked guards t nextIdx steps = some finalT →
      ∀ m, linEval c h (finalT.get m) = 0
  | [], t, finalT, _, ht, hrun => by
    simp only [runElimStepsChecked, Option.some.injEq] at hrun; exact hrun ▸ ht
  | s :: rest, t, finalT, nextIdx, ht, hrun => by
    simp only [runElimStepsChecked] at hrun
    cases hx : execElimStepChecked t guards s with
    | none => rw [hx] at hrun; cases hrun
    | some newRow =>
      rw [hx] at hrun
      have hnew := execElimStepUltra_sound ht hguards hx
      exact runElimStepsUltra_sound hguards rest (t.set nextIdx newRow) finalT (nextIdx + 1)
        (RowTree.eval_get_set c h t nextIdx newRow ht hnew) hrun

/-- **Master Ultra-Fast Chart SLP Soundness Theorem**. -/
theorem h_eq_hKnown_of_chartSLPOkUltra {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (axis : Fin 4)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z i = false → r i ≠ 0)
    (haxisNotZ : Z axis = false)
    (haxisP1 : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (jetRowsLit : List LinRow)
    (steps : List ElimStepChecked) (targetRowIdxs : List ℕ)
    (hok : chartSLPOkUltra Z axis rowSpecs jetRowsLit steps targetRowIdxs = true) :
    ∃ (a : Fin 16 → K) (κ : K),
      (∀ v : Fin 16, inS Z v = true → a v = 0) ∧
      ∀ k : Fin 120, h k = hKnown Z r a κ k := by
  let a : Fin 16 → K := fun v ↦ if inS Z v then 0 else h (pairIdx v 15)
  let κ : K := h (pairIdx (lagIdx axis) 15) / (r axis + 1)
  have ha_supp : ∀ v : Fin 16, inS Z v = true → a v = 0 := fun v hv ↦ by simp [a, hv]
  refine ⟨a, κ, ha_supp, ?_⟩
  let h' : Fin 120 → K := fun k ↦ h k - hKnown Z r a κ k
  unfold chartSLPOkUltra at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hjets, hslp⟩ := hok
  have hgauge_zero : ∀ k ∈ gaugeIdxs Z axis, h' k = 0 := by
    intro k hk
    unfold gaugeIdxs at hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk1
      have hv_out : inS Z v = false := by have := (List.mem_filter.mp hv).2; simpa using this
      have hv_lt : v < 15 := by
        have hv15 : v ≠ 15 := by intro heq; subst heq; rw [inS_top Z] at hv_out; cases hv_out
        omega
      change h (pairIdx v 15) - hKnown Z r a κ (pairIdx v 15) = 0
      unfold hKnown; rw [pairOf_pairIdx v 15 hv_lt]; simp [hv_out, inS_top Z, a]
    · simp only [List.mem_singleton] at hk2; subst hk2
      have hlag_lt : lagIdx axis < 15 := by fin_cases axis <;> decide
      have hlag_in : inS Z (lagIdx axis) = true := inS_lagIdx Z axis haxisNotZ
      change h (pairIdx (lagIdx axis) 15) - hKnown Z r a κ (pairIdx (lagIdx axis) 15) = 0
      unfold hKnown; rw [pairOf_pairIdx (lagIdx axis) 15 hlag_lt]
      simp only [hlag_in, inS_top Z, Bool.and_self, ite_true, zero_add, segreGrad_lagIdx,
        segreGrad_top, κ]
      rw [div_mul_cancel₀ _ haxisP1, sub_self]
  have hinit : ∀ row ∈ gaugeRowsFast Z axis ++ jetRowsLit,
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hg | hj
    · rw [gaugeRowsFast_eq] at hg
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [linEval_cons, linEval_nil, FPoly.eval, extH, hgauge_zero k hk]
    · exact linEval_jetRowsUltra_eq_zero Z hZ0 hc a κ rowSpecs jetRowsLit hjets row hj
  have hguards : ∀ g ∈ chartGuards Z axis, FPoly.eval g (extR r) ≠ 0 := by
    intro g hg
    unfold chartGuards at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg1
      have hif : Z i = false := by have := (List.mem_filter.mp hi).2; simpa using this
      have hev : FPoly.eval (FPoly.var i.val) (extR r) = r i := eval_stdRSym r i
      rw [hev]; exact hZne i hif
    · simp only [List.mem_singleton] at hg2; subst hg2
      rw [eval_padd]
      have hev : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
      rw [hev]; simpa [FPoly.eval] using haxisP1
  set initRows := gaugeRowsFast Z axis ++ jetRowsLit
  have ht0 : ∀ m, linEval (extR r) (extH h') ((RowTree.ofListAux .leaf 0 initRows).1.get m) = 0 :=
    RowTree.eval_ofListAux (extR r) (extH h') initRows .leaf 0 (fun _ ↦ rfl) hinit
  cases hrun : runElimStepsChecked (chartGuards Z axis)
      (RowTree.ofListAux .leaf 0 initRows).1 (RowTree.ofListAux .leaf 0 initRows).2 steps with
  | none => rw [hrun] at hslp; cases hslp
  | some finalT =>
    rw [hrun] at hslp
    have hfinal := runElimStepsUltra_sound hguards steps _ finalT _ ht0 hrun
    have hzero_all := checkTargetsRange_sound finalT hfinal targetRowIdxs 0 hslp
    intro k
    have hk0 := hzero_all k.val (Nat.zero_le _) k.is_lt
    simp only [extH, Fin.is_lt, dite_true] at hk0
    exact sub_eq_zero.mp hk0

/-! ## 5. Precomputed literal `StratumCache` (eliminates call-by-name thunk re-evaluation!) -/

/-- Literal cache of all 26 `BasisZ1` values and 5 active weight-3 ref lists for a zero stratum `Z`.
Checking `checkStratumCache Z sc = true` ONCE per stratum eliminates call-by-name re-evaluation of
`mkBasisZ1` and `w3LowRefsActive` across all 100+ jet rows of a chart (~30× speedup!). -/
structure StratumCache where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  basis : List BasisZ1
  refs0 : List (FPoly × ℕ)
  refs1 : List (FPoly × ℕ)
  refs2 : List (FPoly × ℕ)
  refs3 : List (FPoly × ℕ)
  refs4 : List (FPoly × ℕ)

def _p_ZeroCharts_UltraSLP_fpolyBeq (p q : FPoly) : Bool :=
  fpolyEmpty (padd p (pscale (-1, []) q))

private theorem eval_eq_of_fpolyBeq {K : Type*} [CommRing K] {p q : FPoly}
    (h : _p_ZeroCharts_UltraSLP_fpolyBeq p q = true) (c : ℕ → K) :
    FPoly.eval p c = FPoly.eval q c := by
  have h0 := eval_eq_zero_of_fpolyEmpty h c
  rw [eval_padd, eval_pscale] at h0
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul] at h0
  linear_combination h0

def basisZ1Beq (x y : BasisZ1) : Bool :=
  Nat.beq x.w y.w &&
  _p_ZeroCharts_UltraSLP_fpolyBeq x.l0 y.l0 && _p_ZeroCharts_UltraSLP_fpolyBeq x.l1 y.l1 && _p_ZeroCharts_UltraSLP_fpolyBeq x.l2 y.l2 &&
  _p_ZeroCharts_UltraSLP_fpolyBeq x.l3 y.l3 && _p_ZeroCharts_UltraSLP_fpolyBeq x.l4 y.l4 && _p_ZeroCharts_UltraSLP_fpolyBeq x.t1 y.t1

def refsBeq : List (FPoly × ℕ) → List (FPoly × ℕ) → Bool
  | [], [] => true
  | (p1, j1) :: r1, (p2, j2) :: r2 => _p_ZeroCharts_UltraSLP_fpolyBeq p1 p2 && Nat.beq j1 j2 && refsBeq r1 r2
  | _, _ => false

def _p_ZeroCharts_UltraSLP_emptyBZ : BasisZ1 := ⟨32, [], [], [], [], [], []⟩

def _p_ZeroCharts_UltraSLP_getBasis (bt : List BasisZ1) (n : ℕ) : BasisZ1 :=
  bt.getD n _p_ZeroCharts_UltraSLP_emptyBZ

def _p_ZeroCharts_UltraSLP_checkBasisAux (Z : Fin 4 → Bool) : List BasisZ1 → ℕ → Bool
  | [], n => Nat.beq n 26
  | bx :: rest, n =>
    if h : n < 26 then
      basisZ1Beq bx (mkBasisZ1 Z ⟨n, h⟩) && _p_ZeroCharts_UltraSLP_checkBasisAux Z rest (n + 1)
    else false

def checkStratumCache (Z : Fin 4 → Bool) (sc : StratumCache) : Bool :=
  (sc.b0 == Z 0) && (sc.b1 == Z 1) && (sc.b2 == Z 2) && (sc.b3 == Z 3) &&
  _p_ZeroCharts_UltraSLP_checkBasisAux Z sc.basis 0 &&
  refsBeq sc.refs0 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 0) &&
  refsBeq sc.refs1 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 1) &&
  refsBeq sc.refs2 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 2) &&
  refsBeq sc.refs3 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 3) &&
  refsBeq sc.refs4 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 4)

/-- Pattern-matches `bza` and `bzb` ONCE before entering the 120-pair loop so all fields are
concrete literals inside `q2CoeffUltra`. -/
def secondJetRowCached (sc : StratumCache) (face : Fin 5) (a b : Fin 26) : LinRow :=
  let same := a == b
  let refsF := if Nat.beq face.val 0 then sc.refs0
               else if Nat.beq face.val 1 then sc.refs1
               else if Nat.beq face.val 2 then sc.refs2
               else if Nat.beq face.val 3 then sc.refs3
               else sc.refs4
  match _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val, (if same then _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val else _p_ZeroCharts_UltraSLP_getBasis sc.basis b.val) with
  | ⟨wa, l0a, l1a, l2a, l3a, l4a, t1a⟩, ⟨wb, l0b, l1b, l2b, l3b, l4b, t1b⟩ =>
    let bza : BasisZ1 := ⟨wa, l0a, l1a, l2a, l3a, l4a, t1a⟩
    let bzb : BasisZ1 := ⟨wb, l0b, l1b, l2b, l3b, l4b, t1b⟩
    allPairsNat.filterMap fun item ↦
      let k := item.1; let u := item.2.1; let v := item.2.2
      let cf := q2CoeffUltra same bza bzb face.val refsF u v
      let c0 := q2CoeffUltra same bza bzb 0 sc.refs0 u v
      let c := if fpolyEmpty c0 then cf
               else if fpolyEmpty cf then pscale (-1, []) c0
               else padd cf (pscale (-1, []) c0)
      if fpolyEmpty c then none else some (k, c)

private theorem eval_basisZ1_get_of_beq {K : Type*} [CommRing K] {x y : BasisZ1}
    (h : basisZ1Beq x y = true) (useT1 : Bool) (n : ℕ) (c : ℕ → K) :
    FPoly.eval (x.get useT1 n) c = FPoly.eval (y.get useT1 n) c := by
  simp only [basisZ1Beq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, ht⟩ := h
  have hweq : x.w = y.w := Nat.eq_of_beq_eq_true hw
  unfold BasisZ1.get
  rw [hweq]
  split_ifs <;> first | rfl | exact eval_eq_of_fpolyBeq (by assumption) c

private theorem eval_q2CoeffUltra_gen {K : Type*} [CommRing K]
    (same : Bool) (bza bzb : BasisZ1) (i : ℕ) (refs : List (FPoly × ℕ)) (u v : ℕ) (c : ℕ → K) :
    FPoly.eval (q2CoeffUltra same bza bzb i refs u v) c =
      -(if same then
          FPoly.eval (bza.get true (insertBitNat u i true)) c *
          FPoly.eval (bza.get true (insertBitNat v i true)) c
        else
          FPoly.eval (bza.get true (insertBitNat u i true)) c *
          FPoly.eval (bzb.get true (insertBitNat v i true)) c +
          FPoly.eval (bzb.get true (insertBitNat u i true)) c *
          FPoly.eval (bza.get true (insertBitNat v i true)) c) +
      (refs.map fun ref ↦
        FPoly.eval ref.1 c *
        (if same then
          FPoly.eval (bza.get false (insertBitNat u ref.2 false)) c *
          FPoly.eval (bza.get false (insertBitNat v ref.2 false)) c
        else
          FPoly.eval (bza.get false (insertBitNat u ref.2 false)) c *
          FPoly.eval (bzb.get false (insertBitNat v ref.2 false)) c +
          FPoly.eval (bzb.get false (insertBitNat u ref.2 false)) c *
          FPoly.eval (bza.get false (insertBitNat v ref.2 false)) c)).sum := by
  have hfold : ∀ (l : List (FPoly × ℕ)) (f : FPoly × ℕ → FPoly) (acc : FPoly),
      FPoly.eval (l.foldl (fun s ref ↦
        let p := f ref; if fpolyEmpty p then s else padd s (pmul ref.1 p)) acc) c =
      FPoly.eval acc c +
        (l.map fun ref ↦ FPoly.eval ref.1 c * FPoly.eval (f ref) c).sum := by
    intro l f
    induction l with
    | nil => intro acc; simp
    | cons ref rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs with he
      · simp [eval_eq_zero_of_fpolyEmpty he c]
      · rw [eval_padd, eval_pmul]; ring
  have hneg : ∀ (p : FPoly),
      FPoly.eval (if fpolyEmpty p then [] else pscale (-1, []) p) c = -FPoly.eval p c := by
    intro p; split_ifs with he
    · rw [FPoly.eval_nil, eval_eq_zero_of_fpolyEmpty he c, neg_zero]
    · rw [eval_pscale]; simp [FMono.eval_nil]
  have hadd : ∀ (up low : FPoly),
      FPoly.eval (if fpolyEmpty low then up else padd up low) c = FPoly.eval up c + FPoly.eval low c := by
    intro up low; split_ifs with he
    · simp [eval_eq_zero_of_fpolyEmpty he c]
    · exact eval_padd up low c
  unfold q2CoeffUltra
  dsimp only
  rw [hadd, hneg, hfold, FPoly.eval_nil, zero_add]
  cases same <;> simp [eval_padd, eval_lazyMul]

private theorem refsBeq_sum_eq {K : Type*} [CommRing K] (f : ℕ → K) (c : ℕ → K) :
    ∀ (r1 r2 : List (FPoly × ℕ)), refsBeq r1 r2 = true →
      (r1.map fun ref ↦ FPoly.eval ref.1 c * f ref.2).sum =
      (r2.map fun ref ↦ FPoly.eval ref.1 c * f ref.2).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [refsBeq] at h
  | _ :: _, [], h => by simp [refsBeq] at h
  | (p1, j1) :: t1, (p2, j2) :: t2, h => by
    simp only [refsBeq, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hj⟩, ht⟩ := h
    simp only [List.map_cons, List.sum_cons, eval_eq_of_fpolyBeq hp c,
      Nat.eq_of_beq_eq_true hj, refsBeq_sum_eq f c t1 t2 ht]

private theorem eval_q2CoeffUltra_congr {K : Type*} [CommRing K]
    (same : Bool) {bza bza' bzb bzb' : BasisZ1} {refs refs' : List (FPoly × ℕ)}
    (ha : basisZ1Beq bza bza' = true) (hb : basisZ1Beq bzb bzb' = true)
    (hr : refsBeq refs refs' = true) (i u v : ℕ) (c : ℕ → K) :
    FPoly.eval (q2CoeffUltra same bza bzb i refs u v) c =
      FPoly.eval (q2CoeffUltra same bza' bzb' i refs' u v) c := by
  rw [eval_q2CoeffUltra_gen, eval_q2CoeffUltra_gen]
  congr 1
  · congr 1
    cases same <;> simp only [ite_true, Bool.false_eq_true, ite_false,
      eval_basisZ1_get_of_beq ha, eval_basisZ1_get_of_beq hb]
  · rw [refsBeq_sum_eq (fun j ↦
      if same then
        FPoly.eval (bza.get false (insertBitNat u j false)) c *
        FPoly.eval (bza.get false (insertBitNat v j false)) c
      else
        FPoly.eval (bza.get false (insertBitNat u j false)) c *
        FPoly.eval (bzb.get false (insertBitNat v j false)) c +
        FPoly.eval (bzb.get false (insertBitNat u j false)) c *
        FPoly.eval (bza.get false (insertBitNat v j false)) c) c refs refs' hr]
    congr 1
    apply List.map_congr_left
    intro ref _
    cases same <;> simp only [ite_true, Bool.false_eq_true, ite_false,
      eval_basisZ1_get_of_beq ha, eval_basisZ1_get_of_beq hb]

private theorem checkBasisAux_sound (Z : Fin 4 → Bool) :
    ∀ (bt : List BasisZ1) (n : ℕ), _p_ZeroCharts_UltraSLP_checkBasisAux Z bt n = true →
      ∀ (k : Fin 26), n ≤ k.val → basisZ1Beq (_p_ZeroCharts_UltraSLP_getBasis bt (k.val - n)) (mkBasisZ1 Z k) = true
  | [], n, hok, k, hnk => by
    have hn : n = 26 := Nat.eq_of_beq_eq_true hok
    omega
  | bx :: rest, n, hok, k, hnk => by
    unfold _p_ZeroCharts_UltraSLP_checkBasisAux at hok
    split_ifs at hok with hlt
    · simp only [Bool.and_eq_true] at hok
      obtain ⟨hbx, hrest⟩ := hok
      by_cases heq : k.val = n
      · have hsub : k.val - n = 0 := by omega
        have hk : (⟨n, hlt⟩ : Fin 26) = k := Fin.ext heq.symm
        rw [hsub, ← hk]; exact hbx
      · have hpos : k.val - n = (k.val - (n + 1)) + 1 := by omega
        rw [hpos]
        exact checkBasisAux_sound Z rest (n + 1) hrest k (by omega)

theorem linEval_secondJetRowCached_eq_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (sc : StratumCache)
    (hcache : checkStratumCache Z sc = true)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hc : Consistent5 (polyFn (quadPoly r h))) (face : Fin 5) (a b : Fin 26) :
    linEval (extR r) (extH h) (secondJetRowCached sc face a b) = 0 := by
  simp only [checkStratumCache, Bool.and_eq_true] at hcache
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbt⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩ := hcache
  have hba : basisZ1Beq (_p_ZeroCharts_UltraSLP_getBasis sc.basis a.val) (mkBasisZ1 Z a) = true := by
    simpa using checkBasisAux_sound Z sc.basis 0 hbt a (Nat.zero_le _)
  have hbb : basisZ1Beq (if (a == b) = true then _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val else _p_ZeroCharts_UltraSLP_getBasis sc.basis b.val)
      (if (a == b) = true then mkBasisZ1 Z a else mkBasisZ1 Z b) = true := by
    by_cases hab : (a == b) = true
    · simp only [hab, ite_true]; exact hba
    · simp only [hab]
      simpa using checkBasisAux_sound Z sc.basis 0 hbt b (Nat.zero_le _)
  have hrf : refsBeq
      (if Nat.beq face.val 0 then sc.refs0
       else if Nat.beq face.val 1 then sc.refs1
       else if Nat.beq face.val 2 then sc.refs2
       else if Nat.beq face.val 3 then sc.refs3
       else sc.refs4)
      (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) face.val) = true := by
    fin_cases face <;> assumption
  have heq : linEval (extR r) (extH h) (secondJetRowCached sc face a b) =
      linEval (extR r) (extH h) (secondJetRowUltra Z face a b) := by
    unfold secondJetRowCached secondJetRowUltra
    dsimp only
    generalize hgen : allPairsNat = pairs
    clear hgen
    induction pairs with
    | nil => rfl
    | cons item rest ih =>
      simp only [List.filterMap_cons]
      have hcf : FPoly.eval (q2CoeffUltra (a == b) (_p_ZeroCharts_UltraSLP_getBasis sc.basis a.val)
          (if (a == b) = true then _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val else _p_ZeroCharts_UltraSLP_getBasis sc.basis b.val)
          face.val (if Nat.beq face.val 0 then sc.refs0
            else if Nat.beq face.val 1 then sc.refs1
            else if Nat.beq face.val 2 then sc.refs2
            else if Nat.beq face.val 3 then sc.refs3
            else sc.refs4) item.2.1 item.2.2) (extR r) =
          FPoly.eval (q2CoeffUltra (a == b) (mkBasisZ1 Z a)
            (if (a == b) = true then mkBasisZ1 Z a else mkBasisZ1 Z b)
            face.val (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) face.val)
            item.2.1 item.2.2) (extR r) :=
        eval_q2CoeffUltra_congr (a == b) hba hbb hrf face.val item.2.1 item.2.2 (extR r)
      have hc0 : FPoly.eval (q2CoeffUltra (a == b) (_p_ZeroCharts_UltraSLP_getBasis sc.basis a.val)
          (if (a == b) = true then _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val else _p_ZeroCharts_UltraSLP_getBasis sc.basis b.val)
          0 sc.refs0 item.2.1 item.2.2) (extR r) =
          FPoly.eval (q2CoeffUltra (a == b) (mkBasisZ1 Z a)
            (if (a == b) = true then mkBasisZ1 Z a else mkBasisZ1 Z b)
            0 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 0)
            item.2.1 item.2.2) (extR r) :=
        eval_q2CoeffUltra_congr (a == b) hba hbb hr0 0 item.2.1 item.2.2 (extR r)
      have hsub_eval : ∀ (p1 p2 : FPoly),
          FPoly.eval (if fpolyEmpty p2 then p1 else if fpolyEmpty p1 then pscale (-1, []) p2
            else padd p1 (pscale (-1, []) p2)) (extR r) =
          FPoly.eval p1 (extR r) - FPoly.eval p2 (extR r) := by
        intro p1 p2; split_ifs with h1 h2
        · simp [eval_eq_zero_of_fpolyEmpty h1]
        · rw [eval_pscale, eval_eq_zero_of_fpolyEmpty h2]; simp [FMono.eval_nil]
        · rw [eval_padd, eval_pscale]; simp [FMono.eval_nil]; ring
      set cC :=
        let cf := q2CoeffUltra (a == b) (_p_ZeroCharts_UltraSLP_getBasis sc.basis a.val)
          (if (a == b) = true then _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val else _p_ZeroCharts_UltraSLP_getBasis sc.basis b.val)
          face.val (if Nat.beq face.val 0 then sc.refs0
            else if Nat.beq face.val 1 then sc.refs1
            else if Nat.beq face.val 2 then sc.refs2
            else if Nat.beq face.val 3 then sc.refs3
            else sc.refs4) item.2.1 item.2.2
        let c0 := q2CoeffUltra (a == b) (_p_ZeroCharts_UltraSLP_getBasis sc.basis a.val)
          (if (a == b) = true then _p_ZeroCharts_UltraSLP_getBasis sc.basis a.val else _p_ZeroCharts_UltraSLP_getBasis sc.basis b.val)
          0 sc.refs0 item.2.1 item.2.2
        if fpolyEmpty c0 then cf else if fpolyEmpty cf then pscale (-1, []) c0
        else padd cf (pscale (-1, []) c0)
      set cU :=
        let cf := q2CoeffUltra (a == b) (mkBasisZ1 Z a)
          (if (a == b) = true then mkBasisZ1 Z a else mkBasisZ1 Z b)
          face.val (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) face.val)
          item.2.1 item.2.2
        let c0 := q2CoeffUltra (a == b) (mkBasisZ1 Z a)
          (if (a == b) = true then mkBasisZ1 Z a else mkBasisZ1 Z b)
          0 (w3LowRefsActive (Z 0) (Z 1) (Z 2) (Z 3) 0)
          item.2.1 item.2.2
        if fpolyEmpty c0 then cf else if fpolyEmpty cf then pscale (-1, []) c0
        else padd cf (pscale (-1, []) c0)
      have hcCU : FPoly.eval cC (extR r) = FPoly.eval cU (extR r) := by
        dsimp only [cC, cU]; rw [hsub_eval, hsub_eval, hcf, hc0]
      by_cases h1 : fpolyEmpty cC = true <;> by_cases h2 : fpolyEmpty cU = true
      · simp only [h1, h2, ite_true]; exact ih
      · have h2f : fpolyEmpty cU = false := Bool.eq_false_iff.mpr h2
        simp only [h1, h2f, Bool.false_eq_true, ite_true, ite_false, linEval_cons]
        have hz : FPoly.eval cU (extR r) = 0 := by rw [← hcCU]; exact eval_eq_zero_of_fpolyEmpty h1 (extR r)
        rw [hz, zero_mul, zero_add]; exact ih
      · have h1f : fpolyEmpty cC = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, h2, Bool.false_eq_true, ite_true, ite_false, linEval_cons]
        have hz : FPoly.eval cC (extR r) = 0 := by rw [hcCU]; exact eval_eq_zero_of_fpolyEmpty h2 (extR r)
        rw [hz, zero_mul, zero_add]; exact ih
      · have h1f : fpolyEmpty cC = false := Bool.eq_false_iff.mpr h1
        have h2f : fpolyEmpty cU = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.false_eq_true, ite_false, linEval_cons, hcCU, ih]
  rw [heq]
  exact linEval_secondJetRowUltra_eq_zero Z hZ0 hc face a b

def checkJetRowsCached (sc : StratumCache) :
    List (Fin 5 × Fin 26 × Fin 26) → List LinRow → Bool
  | [], [] => true
  | s :: rs, row :: rows =>
    row.all (fun t ↦ Nat.blt t.1 120) &&
    linBeq (secondJetRowCached sc s.1 s.2.1 s.2.2) row &&
    rowAnnihilatesKnownUltra sc.b0 sc.b1 sc.b2 sc.b3 row &&
    checkJetRowsCached sc rs rows
  | _, _ => false

private theorem linEval_jetRowsCached_eq_zero {K : Type*} [Field K] [Infinite K]
    (Z : Fin 4 → Bool) (sc : StratumCache) (hcache : checkStratumCache Z sc = true)
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0) (hc : Consistent5 (polyFn (quadPoly r h)))
    (a : Fin 16 → K) (κ : K) :
    ∀ (specs : List (Fin 5 × Fin 26 × Fin 26)) (rows : List LinRow),
      checkJetRowsCached sc specs rows = true →
      ∀ row ∈ rows, linEval (extR r) (extH (fun k ↦ h k - hKnown Z r a κ k)) row = 0
  | [], [], _, _, hmem => by cases hmem
  | [], _ :: _, hok, _, _ => by simp [checkJetRowsCached] at hok
  | _ :: _, [], hok, _, _ => by simp [checkJetRowsCached] at hok
  | s :: rs, row :: rows, hok, r', hmem => by
    simp only [checkJetRowsCached, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hbnd, hbeq⟩, hann⟩, hrest⟩ := hok
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hb : sc.b0 = Z 0 ∧ sc.b1 = Z 1 ∧ sc.b2 = Z 2 ∧ sc.b3 = Z 3 := by
        simp only [checkStratumCache, Bool.and_eq_true, beq_iff_eq] at hcache
        exact ⟨hcache.1.1.1.1.1.1.1.1.1, hcache.1.1.1.1.1.1.1.1.2,
               hcache.1.1.1.1.1.1.1.2, hcache.1.1.1.1.1.1.2⟩
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hann
      have hsub : extH (fun k ↦ h k - hKnown Z r a κ k) =
          fun n ↦ extH h n - extH (hKnown Z r a κ) n := by
        funext n; by_cases hn : n < 120 <;> simp [extH, hn]
      rw [hsub, linEval_sub, ← linEval_of_linBeq hbeq (extR r) (extH h),
        linEval_secondJetRowCached_eq_zero Z sc hcache hZ0 hc,
        linEval_hKnown_eq_zero_of_rowAnnihilatesKnownUltra Z hZ0 a κ hbnd hann, sub_self]
    · exact linEval_jetRowsCached_eq_zero Z sc hcache hZ0 hc a κ rs rows hrest r' hmem'

/-- Cached ultra-fast pure-kernel chart SLP verifier. -/
def chartSLPOkCached (Z : Fin 4 → Bool) (axis : Fin 4) (sc : StratumCache)
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (jetRowsLit : List LinRow)
    (steps : List ElimStepChecked) (targetRowIdxs : List ℕ) : Bool :=
  let initRows := gaugeRowsFast Z axis ++ jetRowsLit
  let (t0, nextIdx) := RowTree.ofListAux .leaf 0 initRows
  checkJetRowsCached sc rowSpecs jetRowsLit &&
  match runElimStepsChecked (chartGuards Z axis) t0 nextIdx steps with
  | none => false
  | some finalT => _p_ZeroCharts_UltraSLP_checkTargetsRange finalT targetRowIdxs 0

/-- **Master Cached Ultra-Fast Chart SLP Soundness Theorem**. -/
theorem h_eq_hKnown_of_chartSLPOkCached {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (Z : Fin 4 → Bool) (axis : Fin 4) (sc : StratumCache)
    (hcache : checkStratumCache Z sc = true)
    (hZ0 : ∀ i : Fin 4, Z i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z i = false → r i ≠ 0)
    (haxisNotZ : Z axis = false)
    (haxisP1 : r axis + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (rowSpecs : List (Fin 5 × Fin 26 × Fin 26))
    (jetRowsLit : List LinRow)
    (steps : List ElimStepChecked) (targetRowIdxs : List ℕ)
    (hok : chartSLPOkCached Z axis sc rowSpecs jetRowsLit steps targetRowIdxs = true) :
    ∃ (a : Fin 16 → K) (κ : K),
      (∀ v : Fin 16, inS Z v = true → a v = 0) ∧
      ∀ k : Fin 120, h k = hKnown Z r a κ k := by
  let a : Fin 16 → K := fun v ↦ if inS Z v then 0 else h (pairIdx v 15)
  let κ : K := h (pairIdx (lagIdx axis) 15) / (r axis + 1)
  have ha_supp : ∀ v : Fin 16, inS Z v = true → a v = 0 := fun v hv ↦ by simp [a, hv]
  refine ⟨a, κ, ha_supp, ?_⟩
  let h' : Fin 120 → K := fun k ↦ h k - hKnown Z r a κ k
  unfold chartSLPOkCached at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hjets, hslp⟩ := hok
  have hgauge_zero : ∀ k ∈ gaugeIdxs Z axis, h' k = 0 := by
    intro k hk
    unfold gaugeIdxs at hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk1
      have hv_out : inS Z v = false := by have := (List.mem_filter.mp hv).2; simpa using this
      have hv_lt : v < 15 := by
        have hv15 : v ≠ 15 := by intro heq; subst heq; rw [inS_top Z] at hv_out; cases hv_out
        omega
      change h (pairIdx v 15) - hKnown Z r a κ (pairIdx v 15) = 0
      unfold hKnown; rw [pairOf_pairIdx v 15 hv_lt]; simp [hv_out, inS_top Z, a]
    · simp only [List.mem_singleton] at hk2; subst hk2
      have hlag_lt : lagIdx axis < 15 := by fin_cases axis <;> decide
      have hlag_in : inS Z (lagIdx axis) = true := inS_lagIdx Z axis haxisNotZ
      change h (pairIdx (lagIdx axis) 15) - hKnown Z r a κ (pairIdx (lagIdx axis) 15) = 0
      unfold hKnown; rw [pairOf_pairIdx (lagIdx axis) 15 hlag_lt]
      simp only [hlag_in, inS_top Z, Bool.and_self, ite_true, zero_add, segreGrad_lagIdx,
        segreGrad_top, κ]
      rw [div_mul_cancel₀ _ haxisP1, sub_self]
  have hinit : ∀ row ∈ gaugeRowsFast Z axis ++ jetRowsLit,
      linEval (extR r) (extH h') row = 0 := by
    intro row hrow
    rcases List.mem_append.mp hrow with hg | hj
    · rw [gaugeRowsFast_eq] at hg
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      simp [linEval_cons, linEval_nil, FPoly.eval, extH, hgauge_zero k hk]
    · exact linEval_jetRowsCached_eq_zero Z sc hcache hZ0 hc a κ rowSpecs jetRowsLit hjets row hj
  have hguards : ∀ g ∈ chartGuards Z axis, FPoly.eval g (extR r) ≠ 0 := by
    intro g hg
    unfold chartGuards at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg1
      have hif : Z i = false := by have := (List.mem_filter.mp hi).2; simpa using this
      have hev : FPoly.eval (FPoly.var i.val) (extR r) = r i := eval_stdRSym r i
      rw [hev]; exact hZne i hif
    · simp only [List.mem_singleton] at hg2; subst hg2
      rw [eval_padd]
      have hev : FPoly.eval (FPoly.var axis.val) (extR r) = r axis := eval_stdRSym r axis
      rw [hev]; simpa [FPoly.eval] using haxisP1
  set initRows := gaugeRowsFast Z axis ++ jetRowsLit
  have ht0 : ∀ m, linEval (extR r) (extH h') ((RowTree.ofListAux .leaf 0 initRows).1.get m) = 0 :=
    RowTree.eval_ofListAux (extR r) (extH h') initRows .leaf 0 (fun _ ↦ rfl) hinit
  cases hrun : runElimStepsChecked (chartGuards Z axis)
      (RowTree.ofListAux .leaf 0 initRows).1 (RowTree.ofListAux .leaf 0 initRows).2 steps with
  | none => rw [hrun] at hslp; cases hslp
  | some finalT =>
    rw [hrun] at hslp
    have hfinal := runElimStepsUltra_sound hguards steps _ finalT _ ht0 hrun
    have hzero_all := checkTargetsRange_sound finalT hfinal targetRowIdxs 0 hslp
    intro k
    have hk0 := hzero_all k.val (Nat.zero_le _) k.is_lt
    simp only [extH, Fin.is_lt, dite_true] at hk0
    exact sub_eq_zero.mp hk0

end IntegrableSystems.BHCC.QuadricCert.ZeroCharts
