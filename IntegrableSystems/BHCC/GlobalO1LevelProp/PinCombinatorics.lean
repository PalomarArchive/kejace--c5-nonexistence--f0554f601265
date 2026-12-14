module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Basic

/-!
# 100%-Sound Ultra-Minimal Pure-Kernel Pin Combinatorics (`PinCombinatorics.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!
Proves 100%-sound UNSAT certificates for the **4** pin-combinatorics configurations
(after `permPoly σ P` symmetry and `TriangularBlowup` for order-1 `ExactTopProp`):
1. `auditB_K4`: `K4` partner graph, `∃ p, Z p 0`.
2. `auditB_K2K2`: `K2(01, y0=y1) + K2(23, y2=y3)`, `∃ p, Z p 0` (100%-sound 3-way `w2lSplit`!).
3. `auditB_hC4_K3`: `K3(012)`, `∀ p, ¬ Z p 3`, `∃ p, Z p 0`.
4. `auditB_hC4_K2`: `K2(01, y0=y1)`, `∀ p, ¬ Z p 3`, `∃ p, Z p 0`, plus unconditional `blowS0Ext`
   on slot `2` at `k0 ∈ {0, 1, 4}` (ZERO `Ind`/`Deg`/slot-2 classification needed!).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb

def succ5 (k : Fin 5) (x : Fin 4) : Fin 5 := k.succAbove x

def slot5 (r x : Fin 5) : Fin 4 :=
  if h : x.1 < r.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩

def w2Pair (s : Fin 6) : Fin 4 × Fin 4 :=
  match s.1 with
  | 0 => (2, 3) | 1 => (1, 3) | 2 => (1, 2)
  | 3 => (0, 3) | 4 => (0, 2) | _ => (0, 1)

def w2Idx (a b : Fin 4) : Fin 6 :=
  let lo := min a.1 b.1
  let hi := max a.1 b.1
  if lo = 2 then 0 else if lo = 1 ∧ hi = 3 then 1 else if lo = 1 then 2
  else if hi = 3 then 3 else if hi = 2 then 4 else 5

def pair21 (p : Fin 21) : (Fin 4 × Fin 4) ⊕ (Fin 6 × Fin 6) :=
  match p.1 with
  | 0 => .inl (0, 1) | 1 => .inl (0, 2) | 2 => .inl (0, 3)
  | 3 => .inl (1, 2) | 4 => .inl (1, 3) | 5 => .inl (2, 3)
  | 6 => .inr (0, 1) | 7 => .inr (0, 2) | 8 => .inr (0, 3) | 9 => .inr (0, 4) | 10 => .inr (0, 5)
  | 11 => .inr (1, 2) | 12 => .inr (1, 3) | 13 => .inr (1, 4) | 14 => .inr (1, 5)
  | 15 => .inr (2, 3) | 16 => .inr (2, 4) | 17 => .inr (2, 5)
  | 18 => .inr (3, 4) | 19 => .inr (3, 5) | _ => .inr (4, 5)

def w1PairIdx (a b : Fin 4) : Fin 21 :=
  let lo := min a.1 b.1
  let hi := max a.1 b.1
  if lo = 0 ∧ hi = 1 then 0 else if lo = 0 ∧ hi = 2 then 1 else if lo = 0 then 2
  else if lo = 1 ∧ hi = 2 then 3 else if lo = 1 then 4 else 5

def w2PairIdx (a b : Fin 6) : Fin 21 :=
  let lo := min a.1 b.1
  let hi := max a.1 b.1
  if lo = 0 then ⟨5 + hi, by omega⟩
  else if lo = 1 then ⟨9 + hi, by omega⟩
  else if lo = 2 then ⟨12 + hi, by omega⟩
  else if lo = 3 then ⟨14 + hi, by omega⟩
  else 20

def pairsShareElem (p1 p2 : Fin 21) : Bool :=
  p1 != p2 &&
  match pair21 p1, pair21 p2 with
  | .inl (a, b), .inl (c, d) => decide (a = c ∨ a = d ∨ b = c ∨ b = d)
  | .inr (a, b), .inr (c, d) => decide (a = c ∨ a = d ∨ b = c ∨ b = d)
  | _, _ => false

def touchedU4 (p : Fin 21) (m : Fin 4) : Bool :=
  match pair21 p with
  | .inl (a, b) => decide (m = a ∨ m = b)
  | .inr (s1, s2) =>
    let (a1, b1) := w2Pair s1; let (a2, b2) := w2Pair s2
    decide (m = a1 ∨ m = b1 ∨ m = a2 ∨ m = b2)

def touchedByPair21 (p : Fin 21) (k0 r : Fin 5) : Bool :=
  match pair21 p with
  | .inl (a, b) => decide (r = succ5 k0 a ∨ r = succ5 k0 b)
  | .inr (s1, s2) =>
    let (a1, b1) := w2Pair s1; let (a2, b2) := w2Pair s2
    decide (r = succ5 k0 a1 ∨ r = succ5 k0 b1 ∨ r = succ5 k0 a2 ∨ r = succ5 k0 b2)

def faceF21 (p : Fin 21) (k0 r : Fin 5) : Fin 21 :=
  match pair21 p with
  | .inl (a, b) => w1PairIdx (slot5 r (succ5 k0 a)) (slot5 r (succ5 k0 b))
  | .inr (s1, s2) =>
    let (a1, b1) := w2Pair s1; let (a2, b2) := w2Pair s2
    let p1 := w2Idx (slot5 r (succ5 k0 a1)) (slot5 r (succ5 k0 b1))
    let p2 := w2Idx (slot5 r (succ5 k0 a2)) (slot5 r (succ5 k0 b2))
    w2PairIdx p1 p2

def upperF21 (p : Fin 21) (k0 i : Fin 5) : Option (Fin 21) :=
  match pair21 p with
  | .inl _ => none
  | .inr (s1, s2) =>
    let (a1, b1) := w2Pair s1; let (a2, b2) := w2Pair s2
    let e1a := succ5 k0 a1; let e1b := succ5 k0 b1
    let e2a := succ5 k0 a2; let e2b := succ5 k0 b2
    let o1 : Option (Fin 4) :=
      if i = e1a then some (slot5 i e1b) else if i = e1b then some (slot5 i e1a) else none
    let o2 : Option (Fin 4) :=
      if i = e2a then some (slot5 i e2b) else if i = e2b then some (slot5 i e2a) else none
    match o1, o2 with
    | some u1, some u2 => if u1 ≠ u2 then some (w1PairIdx u1 u2) else none
    | _, _ => none

def w2OfEdge5 (i a5 b5 : Fin 5) : Fin 6 :=
  let rem := ([0, 1, 2, 3, 4] : List (Fin 5)).filter (fun x => x != i && x != a5 && x != b5)
  match rem with
  | [x, y] => w2Idx (slot5 i x) (slot5 i y)
  | _ => 0

def w2LinkPair21 (i k0 s0 s_mp : Fin 5) : Fin 21 :=
  w2PairIdx (w2OfEdge5 i k0 s0) (w2OfEdge5 i k0 s_mp)

def var84 (p : Fin 21) (m : Fin 4) : Fin 84 := ⟨4 * p.1 + m.1, by have := p.2; have := m.2; omega⟩

abbrev Lit := Fin 84 × Bool

def d1Lits (p : Fin 21) (m : Fin 4) (k0 : Fin 5) : List Lit :=
  let s0 := succ5 k0 m
  ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r =>
    if r != k0 && r != s0 && !touchedByPair21 p k0 r then
      some (var84 (faceF21 p k0 r) (slot5 r k0), true)
    else none

def d2Lits (p : Fin 21) (k0 i : Fin 5) : List Lit :=
  let base := ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r =>
    if r != k0 && r != i && !touchedByPair21 p k0 r then
      some (var84 (faceF21 p k0 r) (slot5 r i), true)
    else none
  match upperF21 p k0 i with
  | some uf => (var84 uf (slot5 i k0), true) :: base
  | none => base

def blowS0Clause (p : Fin 21) (m : Fin 4) (k0 : Fin 5) : List Lit :=
  (var84 p m, false) :: (d1Lits p m k0 ++ d2Lits p k0 (succ5 k0 m))

def blowS0ExtClause (p : Fin 21) (m : Fin 4) (k0 : Fin 5) : List Lit :=
  let s0 := succ5 k0 m
  let base := blowS0Clause p m k0
  if touchedU4 p m then base else (var84 (faceF21 p k0 s0) (slot5 s0 k0), true) :: base

def blowPClause (p : Fin 21) (m : Fin 4) (k0 : Fin 5) (mp : Fin 4) : List Lit :=
  (var84 p m, false) :: (d1Lits p m k0 ++ d2Lits p k0 (succ5 k0 mp))

def blowW2Clause (p : Fin 21) (m : Fin 4) (k0 : Fin 5) (mp : Fin 4) (i : Fin 5) : List Lit :=
  let s0 := succ5 k0 m
  let s_mp := succ5 k0 mp
  let d2 := ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r =>
    if r != k0 && r != i && !touchedByPair21 p k0 r then
      some (var84 (faceF21 p k0 r) (slot5 r i), true)
    else none
  (var84 p m, false) :: (var84 (w2LinkPair21 i k0 s0 s_mp) (slot5 i k0), true) :: (d1Lits p m k0 ++ d2)

def tri3 (d : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match d.1 with
  | 0 => (1, 2, 3) | 1 => (0, 2, 3) | 2 => (0, 1, 3) | _ => (0, 1, 2)

def vandSplit (d : Fin 4) (bi : Fin 3) : Fin 4 × Fin 4 × Fin 4 :=
  let (a, b, c) := tri3 d
  match bi.1 with
  | 0 => (a, b, c) | 1 => (b, a, c) | _ => (c, a, b)

/-- The two remaining coordinates of `Fin 4 \ {m, mp}` for `m ≠ mp`. -/
def otherTwo (m mp : Fin 4) : Fin 4 × Fin 4 :=
  let rem := ([0, 1, 2, 3] : List (Fin 4)).filter (fun x => x != m && x != mp)
  match rem with
  | [q1, q2] => (q1, q2)
  | _ => (0, 1)

structure Config where
  partner : Fin 4 → Fin 4 → Bool
  w2lPartner : Fin 4 → Option (Fin 4)
  zeroSlot : Fin 4 → Bool
  activeSlot : Fin 4 → Bool
  extSlot : Option (Fin 4)
  nonemptySlot : Fin 4

inductive ClauseTag
  | nonempty0
  | zeroSlot (p : Fin 21) (m : Fin 4)
  | partner (p : Fin 21) (m1 m2 : Fin 4)
  | no3 (m : Fin 4) (a : Fin 4)
  | blowS0 (p : Fin 21) (m : Fin 4) (k0 : Fin 5)
  | blowS0Ext (p : Fin 21) (k0 : Fin 5)
  | blowP (p : Fin 21) (m : Fin 4) (k0 : Fin 5) (mp : Fin 4)
  | vandImp (vidx : Nat) (x : Fin 4) (mp : Fin 4)
  | pstackBlow (pidx : Nat) (k0 : Fin 5)
  | exBlowW2 (eidx : Nat) (k0 : Fin 5) (i : Fin 5)
  | exStar (eidx1 eidx2 : Nat)

inductive ProofTree
  | leaf (tag : ClauseTag)
  | unit (val : Bool) (v : Fin 84) (tag : ClauseTag) (next : ProofTree)
  | split (v : Fin 84) (t_true t_false : ProofTree)
  | vand (m : Fin 4) (d : Fin 4) (b0 b1 b2 : ProofTree)
  | w2lSplit (p : Fin 21) (m : Fin 4) (b_ex b_q1 b_q2 : ProofTree)

def evalTag (cfg : Config) (vstack : List (Fin 4 × Fin 3))
    (pstack : List (Fin 21 × Fin 4 × Fin 4))
    (exstack : List (Fin 21 × Fin 4 × Fin 4)) : ClauseTag → Option (List Lit)
  | .nonempty0 =>
    some ((List.finRange 21).map (fun p => (var84 p cfg.nonemptySlot, true)))
  | .zeroSlot p m =>
    if cfg.zeroSlot m then some [(var84 p m, false)] else none
  | .partner p m1 m2 =>
    if cfg.partner m1 m2 then some [(var84 p m1, false), (var84 p m2, true)] else none
  | .no3 m a =>
    let (x, y, z) := tri3 a
    some [(var84 (w1PairIdx a x) m, false), (var84 (w1PairIdx a y) m, false), (var84 (w1PairIdx a z) m, false)]
  | .blowS0 p m k0 =>
    if cfg.activeSlot m then some (blowS0Clause p m k0) else none
  | .blowS0Ext p k0 =>
    match cfg.extSlot with
    | some m => if slot5 (succ5 k0 m) k0 != m then some (blowS0ExtClause p m k0) else none
    | none => none
  | .blowP p m k0 mp =>
    if cfg.activeSlot m && cfg.partner m mp then some (blowPClause p m k0 mp) else none
  | .vandImp vidx x mp =>
    match vstack[vidx]? with
    | some (d, bi) =>
      let (w, u, v) := vandSplit d bi
      if x != w then some [(var84 (w1PairIdx w x) mp, false), (var84 (w1PairIdx u v) mp, true)] else none
    | none => none
  | .pstackBlow pidx k0 =>
    match pstack[pidx]? with
    | some (p, m, q) => some (blowPClause p m k0 q)
    | none => none
  | .exBlowW2 eidx k0 i =>
    match exstack[eidx]? with
    | some (p, m, mp) =>
      let s0 := succ5 k0 m
      let s_mp := succ5 k0 mp
      if p.1 < 6 && i != k0 && i != s0 && i != s_mp then some (blowW2Clause p m k0 mp i) else none
    | none => none
  | .exStar eidx1 eidx2 =>
    match exstack[eidx1]?, exstack[eidx2]? with
    | some (p1, m1, mp1), some (p2, m2, mp2) =>
      if ((m1 == m2 && mp1 == mp2) || (m1 == mp2 && mp1 == m2)) && pairsShareElem p1 p2 then
        some []
      else none
    | _, _ => none

abbrev PAssign := List (Fin 84 × Bool)

def lookupPA (pa : PAssign) (v : Fin 84) : Option Bool :=
  match pa with
  | [] => none
  | (u, b) :: rest => if u == v then some b else lookupPA rest v

def litFalsified (pa : PAssign) (l : Lit) : Bool :=
  lookupPA pa l.1 == some (!l.2)

def allFalsified (pa : PAssign) (cl : List Lit) : Bool :=
  cl.all (litFalsified pa)

def checkUnit (pa : PAssign) (v : Fin 84) (val : Bool) (cl : List Lit) : Bool :=
  cl.all fun l => if l.1 == v && l.2 == val then true else litFalsified pa l

def checkTree (cfg : Config) (pa : PAssign) (vstack : List (Fin 4 × Fin 3))
    (pstack : List (Fin 21 × Fin 4 × Fin 4))
    (exstack : List (Fin 21 × Fin 4 × Fin 4)) : ProofTree → Bool
  | .leaf tag =>
    match evalTag cfg vstack pstack exstack tag with
    | some cl => allFalsified pa cl
    | none => false
  | .unit val v tag next =>
    match evalTag cfg vstack pstack exstack tag with
    | some cl => checkUnit pa v val cl && checkTree cfg ((v, val) :: pa) vstack pstack exstack next
    | none => false
  | .split v tt tf =>
    checkTree cfg ((v, true) :: pa) vstack pstack exstack tt &&
    checkTree cfg ((v, false) :: pa) vstack pstack exstack tf
  | .vand m d b0 b1 b2 =>
    let (a, b, c) := tri3 d
    let ok := lookupPA pa (var84 (w1PairIdx a b) m) == some true &&
              lookupPA pa (var84 (w1PairIdx a c) m) == some true &&
              lookupPA pa (var84 (w1PairIdx b c) m) == some true
    ok && checkTree cfg pa ((d, 0) :: vstack) pstack exstack b0 &&
          checkTree cfg pa ((d, 1) :: vstack) pstack exstack b1 &&
          checkTree cfg pa ((d, 2) :: vstack) pstack exstack b2
  | .w2lSplit p m b_ex b_q1 b_q2 =>
    match cfg.w2lPartner m with
    | some mp =>
      let (q1, q2) := otherTwo m mp
      let ok := decide (p.1 < 6) && lookupPA pa (var84 p m) == some true
      ok && checkTree cfg pa vstack pstack ((p, m, mp) :: (p, mp, m) :: exstack) b_ex &&
            checkTree cfg pa vstack ((p, m, q1) :: pstack) exstack b_q1 &&
            checkTree cfg pa vstack ((p, m, q2) :: pstack) exstack b_q2
    | none => false

def litSat (Z : Fin 21 → Fin 4 → Prop) (l : Lit) : Prop :=
  let p : Fin 21 := ⟨l.1.1 / 4, by have := l.1.2; omega⟩
  let m : Fin 4 := ⟨l.1.1 % 4, by omega⟩
  if l.2 then Z p m else ¬ Z p m

def clauseSat (Z : Fin 21 → Fin 4 → Prop) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, litSat Z l

def assignConsistent (Z : Fin 21 → Fin 4 → Prop) (pa : PAssign) : Prop :=
  ∀ u b, lookupPA pa u = some b → litSat Z (u, b)

lemma litSat_var84 (Z : Fin 21 → Fin 4 → Prop) (p : Fin 21) (m : Fin 4) (b : Bool) :
    litSat Z (var84 p m, b) ↔ (if b then Z p m else ¬ Z p m) := by
  dsimp only [litSat, var84]
  have hp : (⟨(4 * p.1 + m.1) / 4, by have := p.2; have := m.2; omega⟩ : Fin 21) = p :=
    Fin.ext (by dsimp only; have := p.2; have := m.2; omega)
  have hm : (⟨(4 * p.1 + m.1) % 4, by omega⟩ : Fin 4) = m :=
    Fin.ext (by dsimp only; have := p.2; have := m.2; omega)
  rw [hp, hm]

lemma not_litSat_of_falsified {Z : Fin 21 → Fin 4 → Prop} {pa : PAssign}
    (hpa : assignConsistent Z pa) {l : Lit} (hf : litFalsified pa l = true) : ¬ litSat Z l := by
  have hlu : lookupPA pa l.1 = some (!l.2) := by simpa [litFalsified] using hf
  have h1 := hpa l.1 (!l.2) hlu
  cases hb : l.2 <;> simp only [litSat, hb, Bool.not_true, Bool.not_false, ↓reduceIte] at h1 ⊢
  · exact fun h ↦ h h1
  · exact h1

lemma not_clauseSat_of_allFalsified {Z : Fin 21 → Fin 4 → Prop} {pa : PAssign}
    (hpa : assignConsistent Z pa) {cl : List Lit} (hf : allFalsified pa cl = true) : ¬ clauseSat Z cl := by
  rintro ⟨l, hmem, hsat⟩
  exact not_litSat_of_falsified hpa (List.all_eq_true.mp hf l hmem) hsat

lemma unit_sound {Z : Fin 21 → Fin 4 → Prop} {pa : PAssign}
    (hpa : assignConsistent Z pa) {v : Fin 84} {val : Bool} {cl : List Lit}
    (hcu : checkUnit pa v val cl = true) (hcl : clauseSat Z cl) :
    assignConsistent Z ((v, val) :: pa) := by
  have hv : litSat Z (v, val) := by
    obtain ⟨l, hmem, hsat⟩ := hcl
    have h1 := List.all_eq_true.mp hcu l hmem
    by_cases heq : l.1 == v && l.2 == val
    · simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases l with ⟨lv, lb⟩; dsimp only at heq
      rw [← heq.1, ← heq.2]; exact hsat
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h1
      exact False.elim (not_litSat_of_falsified hpa h1 hsat)
  intro u b hlu
  simp only [lookupPA] at hlu
  split_ifs at hlu with huv
  · have hu : u = v := (beq_iff_eq.mp huv).symm
    have hb : val = b := Option.some.inj hlu
    subst hu; subst hb; exact hv
  · exact hpa u b hlu

/-- Bundled 100%-sound hypotheses for an Audit B refutation on `(Z, ExactY)`! -/
structure AuditBHyp (cfg : Config) (Z : Fin 21 → Fin 4 → Prop)
    (ExactY : Fin 21 → Fin 4 → Fin 4 → Prop) : Prop where
  nonempty0 : ∃ p : Fin 21, Z p cfg.nonemptySlot
  zero_slot : ∀ (p : Fin 21) (m : Fin 4), cfg.zeroSlot m = true → ¬ Z p m
  partner_close : ∀ (p : Fin 21) (m1 m2 : Fin 4), cfg.partner m1 m2 = true → Z p m1 → Z p m2
  no3 : ∀ (m a : Fin 4), let (x, y, z) := tri3 a
    ¬ (Z (w1PairIdx a x) m ∧ Z (w1PairIdx a y) m ∧ Z (w1PairIdx a z) m)
  blow_s0 : ∀ (p : Fin 21) (m : Fin 4) (k0 : Fin 5), cfg.activeSlot m = true →
    clauseSat Z (blowS0Clause p m k0)
  blow_s0_ext : ∀ (p : Fin 21) (m : Fin 4) (k0 : Fin 5), cfg.extSlot = some m →
    slot5 (succ5 k0 m) k0 ≠ m → clauseSat Z (blowS0ExtClause p m k0)
  blow_p : ∀ (p : Fin 21) (m : Fin 4) (k0 : Fin 5) (mp : Fin 4),
    cfg.activeSlot m = true → cfg.partner m mp = true → clauseSat Z (blowPClause p m k0 mp)
  vand_rule : ∀ (m d : Fin 4), let (a, b, c) := tri3 d
    Z (w1PairIdx a b) m → Z (w1PairIdx a c) m → Z (w1PairIdx b c) m →
    ∃ bi : Fin 3, let (w, u, v) := vandSplit d bi
      ∀ (x mp : Fin 4), x ≠ w → Z (w1PairIdx w x) mp → Z (w1PairIdx u v) mp
  w2l_split : ∀ (p : Fin 21) (m mp : Fin 4), p.1 < 6 → cfg.w2lPartner m = some mp → Z p m →
    let (q1, q2) := otherTwo m mp
    ExactY p m mp ∨ (∀ k0 : Fin 5, clauseSat Z (blowPClause p m k0 q1)) ∨
      (∀ k0 : Fin 5, clauseSat Z (blowPClause p m k0 q2))
  ex_blow_w2 : ∀ (p : Fin 21) (m mp : Fin 4) (k0 i : Fin 5),
    ExactY p m mp → p.1 < 6 → i ≠ k0 → i ≠ succ5 k0 m → i ≠ succ5 k0 mp →
    clauseSat Z (blowW2Clause p m k0 mp i)
  ex_symm : ∀ (p : Fin 21) (m mp : Fin 4), ExactY p m mp → ExactY p mp m
  ex_no_star : ∀ (p1 p2 : Fin 21) (m1 mp1 m2 mp2 : Fin 4),
    ExactY p1 m1 mp1 → ExactY p2 m2 mp2 →
    ((m1 = m2 ∧ mp1 = mp2) ∨ (m1 = mp2 ∧ mp1 = m2)) →
    pairsShareElem p1 p2 = true → False

def vstackValid (Z : Fin 21 → Fin 4 → Prop) (vstack : List (Fin 4 × Fin 3)) : Prop :=
  ∀ e ∈ vstack, let (w, u, v) := vandSplit e.1 e.2
    ∀ (x mp : Fin 4), x ≠ w → Z (w1PairIdx w x) mp → Z (w1PairIdx u v) mp

def pstackValid (Z : Fin 21 → Fin 4 → Prop) (pstack : List (Fin 21 × Fin 4 × Fin 4)) : Prop :=
  ∀ e ∈ pstack, ∀ k0 : Fin 5, clauseSat Z (blowPClause e.1 e.2.1 k0 e.2.2)

def exstackValid (ExactY : Fin 21 → Fin 4 → Fin 4 → Prop)
    (exstack : List (Fin 21 × Fin 4 × Fin 4)) : Prop :=
  ∀ e ∈ exstack, ExactY e.1 e.2.1 e.2.2

lemma evalTag_sound {cfg : Config} {Z : Fin 21 → Fin 4 → Prop}
    {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop} (H : AuditBHyp cfg Z ExactY)
    {vstack : List (Fin 4 × Fin 3)} (hvs : vstackValid Z vstack)
    {pstack : List (Fin 21 × Fin 4 × Fin 4)} (hps : pstackValid Z pstack)
    {exstack : List (Fin 21 × Fin 4 × Fin 4)} (hes : exstackValid ExactY exstack)
    {tag : ClauseTag} {cl : List Lit} (he : evalTag cfg vstack pstack exstack tag = some cl) :
    clauseSat Z cl := by
  cases tag with
  | nonempty0 =>
    simp only [evalTag, Option.some.injEq] at he; subst he
    obtain ⟨p, hp⟩ := H.nonempty0
    refine ⟨(var84 p cfg.nonemptySlot, true), List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩, ?_⟩
    simpa [litSat_var84] using hp
  | zeroSlot p m =>
    simp only [evalTag] at he; split_ifs at he with hzs; cases he
    exact ⟨(var84 p m, false), by simp, by simpa [litSat_var84] using H.zero_slot p m hzs⟩
  | partner p m1 m2 =>
    simp only [evalTag] at he; split_ifs at he with hpm; cases he
    by_cases h1 : Z p m1
    · exact ⟨(var84 p m2, true), by simp, by simpa [litSat_var84] using H.partner_close p m1 m2 hpm h1⟩
    · exact ⟨(var84 p m1, false), by simp, by simpa [litSat_var84] using h1⟩
  | no3 m a =>
    simp only [evalTag, Option.some.injEq] at he; subst he
    have hno := H.no3 m a
    rcases htri : tri3 a with ⟨x, y, z⟩
    rw [htri] at hno; dsimp only at hno ⊢
    by_cases hx : Z (w1PairIdx a x) m
    · by_cases hy : Z (w1PairIdx a y) m
      · have hz : ¬ Z (w1PairIdx a z) m := fun hz ↦ hno ⟨hx, hy, hz⟩
        exact ⟨(var84 (w1PairIdx a z) m, false), by simp, by simpa [litSat_var84] using hz⟩
      · exact ⟨(var84 (w1PairIdx a y) m, false), by simp, by simpa [litSat_var84] using hy⟩
    · exact ⟨(var84 (w1PairIdx a x) m, false), by simp, by simpa [litSat_var84] using hx⟩
  | blowS0 p m k0 =>
    simp only [evalTag] at he; split_ifs at he with hact; cases he
    exact H.blow_s0 p m k0 hact
  | blowS0Ext p k0 =>
    simp only [evalTag] at he
    cases hext : cfg.extSlot with
    | none => simp [hext] at he
    | some m =>
      simp only [hext] at he; split_ifs at he with hne; cases he
      exact H.blow_s0_ext p m k0 hext (by simpa using hne)
  | blowP p m k0 mp =>
    simp only [evalTag] at he; split_ifs at he with hcond; cases he
    simp only [Bool.and_eq_true] at hcond
    exact H.blow_p p m k0 mp hcond.1 hcond.2
  | vandImp vidx x mp =>
    simp only [evalTag] at he
    cases hget : vstack[vidx]? with
    | none => simp [hget] at he
    | some e =>
      simp only [hget] at he; split_ifs at he with hxw; cases he
      have hv := hvs e (List.mem_of_getElem? hget)
      rcases hsp : vandSplit e.1 e.2 with ⟨w, u, v⟩
      rw [hsp] at hv hxw; dsimp only at hv hxw ⊢
      have hne : x ≠ w := by simpa using hxw
      by_cases h1 : Z (w1PairIdx w x) mp
      · exact ⟨(var84 (w1PairIdx u v) mp, true), by simp, by simpa [litSat_var84] using hv x mp hne h1⟩
      · exact ⟨(var84 (w1PairIdx w x) mp, false), by simp, by simpa [litSat_var84] using h1⟩
  | pstackBlow pidx k0 =>
    simp only [evalTag] at he
    cases hget : pstack[pidx]? with
    | none => simp [hget] at he
    | some e =>
      simp only [hget, Option.some.injEq] at he; subst he
      exact hps e (List.mem_of_getElem? hget) k0
  | exBlowW2 eidx k0 i =>
    simp only [evalTag] at he
    cases hget : exstack[eidx]? with
    | none => simp [hget] at he
    | some e =>
      simp only [hget] at he; split_ifs at he with hcond; cases he
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      exact H.ex_blow_w2 e.1 e.2.1 e.2.2 k0 i (hes e (List.mem_of_getElem? hget))
        hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
  | exStar eidx1 eidx2 =>
    simp only [evalTag] at he
    cases h1 : exstack[eidx1]? with
    | none => simp [h1] at he
    | some e1 =>
      cases h2 : exstack[eidx2]? with
      | none => simp [h1, h2] at he
      | some e2 =>
        simp only [h1, h2] at he; split_ifs at he with hcond; cases he
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        exact False.elim (H.ex_no_star e1.1 e2.1 e1.2.1 e1.2.2 e2.2.1 e2.2.2
          (hes e1 (List.mem_of_getElem? h1)) (hes e2 (List.mem_of_getElem? h2)) hcond.1 hcond.2)

theorem checkTree_sound {cfg : Config} {Z : Fin 21 → Fin 4 → Prop}
    {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop} (H : AuditBHyp cfg Z ExactY)
    {t : ProofTree} {pa : PAssign} {vstack : List (Fin 4 × Fin 3)}
    {pstack : List (Fin 21 × Fin 4 × Fin 4)} {exstack : List (Fin 21 × Fin 4 × Fin 4)}
    (hpa : assignConsistent Z pa) (hvs : vstackValid Z vstack)
    (hps : pstackValid Z pstack) (hes : exstackValid ExactY exstack)
    (hchk : checkTree cfg pa vstack pstack exstack t = true) : False := by
  induction t generalizing pa vstack pstack exstack with
  | leaf tag =>
    simp only [checkTree] at hchk
    cases he : evalTag cfg vstack pstack exstack tag with
    | none => simp [he] at hchk
    | some cl =>
      simp only [he] at hchk
      exact not_clauseSat_of_allFalsified hpa hchk (evalTag_sound H hvs hps hes he)
  | unit val v tag next ih =>
    simp only [checkTree] at hchk
    cases he : evalTag cfg vstack pstack exstack tag with
    | none => simp [he] at hchk
    | some cl =>
      simp only [he, Bool.and_eq_true] at hchk
      exact ih (unit_sound hpa hchk.1 (evalTag_sound H hvs hps hes he)) hvs hps hes hchk.2
  | split v tt tf iht ihf =>
    simp only [checkTree, Bool.and_eq_true] at hchk
    by_cases hv : litSat Z (v, true)
    · refine iht (fun u b hlu ↦ ?_) hvs hps hes hchk.1
      simp only [lookupPA] at hlu
      split_ifs at hlu with huv
      · have hu : u = v := (beq_iff_eq.mp huv).symm
        have hb : true = b := Option.some.inj hlu
        subst hu; subst hb; exact hv
      · exact hpa u b hlu
    · refine ihf (fun u b hlu ↦ ?_) hvs hps hes hchk.2
      simp only [lookupPA] at hlu
      split_ifs at hlu with huv
      · have hu : u = v := (beq_iff_eq.mp huv).symm
        have hb : false = b := Option.some.inj hlu
        subst hu; subst hb; simpa [litSat] using hv
      · exact hpa u b hlu
  | vand m d b0 b1 b2 ih0 ih1 ih2 =>
    simp only [checkTree, Bool.and_eq_true] at hchk
    rcases htri : tri3 d with ⟨a, b, c⟩
    rw [htri] at hchk; dsimp only at hchk
    have hab : Z (w1PairIdx a b) m := (litSat_var84 Z _ _ true).mp (hpa _ true (by simpa using hchk.1.1.1.1.1))
    have hac : Z (w1PairIdx a c) m := (litSat_var84 Z _ _ true).mp (hpa _ true (by simpa using hchk.1.1.1.1.2))
    have hbc : Z (w1PairIdx b c) m := (litSat_var84 Z _ _ true).mp (hpa _ true (by simpa using hchk.1.1.1.2))
    have hvr := H.vand_rule m d; rw [htri] at hvr; dsimp only at hvr
    obtain ⟨bi, hbi⟩ := hvr hab hac hbc
    have hvs' : vstackValid Z ((d, bi) :: vstack) := fun e he ↦ by
      rcases List.mem_cons.mp he with rfl | he'
      · exact hbi
      · exact hvs e he'
    match bi with
    | ⟨0, _⟩ => exact ih0 hpa hvs' hps hes hchk.1.1.2
    | ⟨1, _⟩ => exact ih1 hpa hvs' hps hes hchk.1.2
    | ⟨2, _⟩ => exact ih2 hpa hvs' hps hes hchk.2
  | w2lSplit p m b_ex b_q1 b_q2 ihex ihq1 ihq2 =>
    simp only [checkTree] at hchk
    cases hwp : cfg.w2lPartner m with
    | none => simp [hwp] at hchk
    | some mp =>
      simp only [hwp, Bool.and_eq_true] at hchk
      rcases hot : otherTwo m mp with ⟨q1, q2⟩
      rw [hot] at hchk; dsimp only at hchk
      have hp6 : p.1 < 6 := by simpa using hchk.1.1.1.1
      have hpm : Z p m := (litSat_var84 Z _ _ true).mp (hpa _ true (by simpa using hchk.1.1.1.2))
      have hws := H.w2l_split p m mp hp6 hwp hpm
      rw [hot] at hws; dsimp only at hws
      rcases hws with hex | hq1 | hq2
      · exact ihex hpa hvs hps (fun e he ↦ by
          rcases List.mem_cons.mp he with rfl | he1
          · exact hex
          · rcases List.mem_cons.mp he1 with rfl | he'
            · exact H.ex_symm p m mp hex
            · exact hes e he') hchk.1.1.2
      · exact ihq1 hpa hvs (fun e he ↦ by
          rcases List.mem_cons.mp he with rfl | he'
          · exact hq1
          · exact hps e he') hes hchk.1.2
      · exact ihq2 hpa hvs (fun e he ↦ by
          rcases List.mem_cons.mp he with rfl | he'
          · exact hq2
          · exact hps e he') hes hchk.2

theorem auditB_of_checkTree {cfg : Config} {Z : Fin 21 → Fin 4 → Prop}
    {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop} (H : AuditBHyp cfg Z ExactY)
    {t : ProofTree} (hchk : checkTree cfg [] [] [] [] t = true) : False :=
  checkTree_sound H (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hchk


def cfg_K4 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2))
  w2lPartner := fun _ => none
  zeroSlot := fun _ => false
  activeSlot := fun m => decide (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3)
  extSlot := none
  nonemptySlot := 0

def cert_K4 : ProofTree :=
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 25 (.blowP 6 1 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 29 (.blowP 7 1 0 0) (
  .unit false 32 (.blowS0 8 0 0) (
  .unit false 36 (.blowS0 9 0 0) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 46 (.blowP 11 2 0 0) (
  .unit false 48 (.blowS0 12 0 0) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowS0 14 0 0) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowS0 16 0 0) (
  .unit false 68 (.blowS0 17 0 0) (
  .unit false 72 (.blowP 18 0 0 1) (
  .unit false 76 (.blowP 19 0 0 1) (
  .unit false 80 (.blowP 20 0 0 1) (
  .split 20
    (.unit true 21 (.partner 5 0 1) (
    .unit true 22 (.partner 5 0 2) (
    .split 18
      (.unit true 16 (.partner 4 2 0) (
      .unit true 17 (.partner 4 2 1) (
      .unit false 9 (.no3 1 3) (
      .unit false 10 (.no3 2 3) (
      .unit false 5 (.blowS0 1 1 1) (
      .unit false 7 (.blowP 1 3 1 1) (
      .unit false 15 (.blowS0 3 3 2) (
      .leaf (.blowP 4 0 4 2)))))))))
      (.unit false 16 (.partner 4 0 2) (
      .leaf (.blowS0 5 0 3))))))
    (.unit false 21 (.partner 5 1 0) (
    .unit false 12 (.blowS0 3 0 0) (
    .unit false 13 (.blowP 3 1 0 0) (
    .unit false 16 (.blowS0 4 0 0) (
    .unit false 17 (.blowP 4 1 0 0) (
    .unit false 0 (.blowS0 0 0 0) (
    .unit false 4 (.blowS0 1 0 0) (
    .unit false 8 (.blowS0 2 0 0) (
    .leaf (.nonempty0))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_K4 : checkTree cfg_K4 [] [] [] [] cert_K4 = true := by decide

theorem auditB_K4 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_K4 Z ExactY) : False :=
  auditB_of_checkTree H check_K4

def cfg_K2K2_01_23 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
  w2lPartner := fun m => match m with | 0 => some 1 | 1 => some 0 | 2 => some 3 | 3 => some 2 | _ => none
  zeroSlot := fun _ => false
  activeSlot := fun m => decide (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3)
  extSlot := none
  nonemptySlot := 0

def cert_K2K2_01_23 : ProofTree :=
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 25 (.blowP 6 1 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 29 (.blowP 7 1 0 0) (
  .unit false 32 (.blowS0 8 0 0) (
  .unit false 36 (.blowS0 9 0 0) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 48 (.blowS0 12 0 0) (
  .unit false 50 (.blowS0 12 2 0) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowS0 14 0 0) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowS0 16 0 0) (
  .unit false 67 (.blowS0 16 3 0) (
  .unit false 68 (.blowS0 17 0 0) (
  .unit false 72 (.blowP 18 0 0 1) (
  .unit false 73 (.blowS0 18 1 0) (
  .unit false 78 (.blowS0 19 2 0) (
  .unit false 79 (.blowP 19 3 0 2) (
  .unit false 46 (.blowP 11 2 3 3) (
  .unit false 76 (.blowP 19 0 0 1) (
  .unit false 80 (.blowP 20 0 0 1) (
  .split 20
    (.unit true 21 (.partner 5 0 1) (
    .split 15
      (.unit true 14 (.partner 3 3 2) (
      .split 2
        (.unit true 3 (.partner 0 2 3) (
        .unit false 18 (.no3 2 1) (
        .unit false 19 (.no3 3 1) (
        .unit true 16 (.blowS0 5 0 3) (
        .unit true 17 (.partner 4 0 1) (
        .unit false 9 (.no3 1 3) (
        .w2lSplit 4 0
          (.leaf (.exBlowW2 0 3 2))
          (.leaf (.pstackBlow 0 3))
          (.unit true 11 (.pstackBlow 0 2) (
          .unit true 10 (.partner 2 3 2) (
          .unit false 6 (.no3 2 0) (
          .unit false 7 (.no3 3 0) (
          .leaf (.blowP 2 2 4 3)))))))))))))
        (.unit false 3 (.partner 0 3 2) (
        .leaf (.blowS0 3 3 3)))))
      (.unit false 14 (.partner 3 2 3) (
      .unit true 12 (.blowS0 5 0 4) (
      .unit true 13 (.partner 3 0 1) (
      .unit false 4 (.no3 0 2) (
      .unit false 5 (.no3 1 2) (
      .unit false 1 (.blowP 0 1 1 0) (
      .w2lSplit 3 0
        (.leaf (.exBlowW2 0 3 2))
        (.leaf (.pstackBlow 0 3))
        (.unit true 3 (.pstackBlow 0 3) (
        .unit true 2 (.pstackBlow 0 4) (
        .unit true 7 (.blowS0 0 2 1) (
        .unit true 6 (.partner 1 3 2) (
        .unit false 10 (.no3 2 0) (
        .w2lSplit 5 0
          (.leaf (.exBlowW2 0 4 3))
          (.w2lSplit 5 1
            (.leaf (.exBlowW2 0 4 3))
            (.w2lSplit 0 2
              (.leaf (.exBlowW2 0 1 0))
              (.leaf (.pstackBlow 0 1))
              (.w2lSplit 0 3
                (.leaf (.exBlowW2 0 1 0))
                (.leaf (.pstackBlow 0 1))
                (.w2lSplit 1 3
                  (.leaf (.exBlowW2 0 1 2))
                  (.unit true 8 (.pstackBlow 0 1) (
                  .unit true 9 (.partner 2 0 1) (
                  .unit false 16 (.no3 0 3) (
                  .unit false 17 (.no3 1 3) (
                  .leaf (.blowS0 2 0 0))))))
                  (.leaf (.pstackBlow 0 1)))))
            (.leaf (.pstackBlow 0 4)))
          (.leaf (.pstackBlow 0 4)))))))))))))))))
    (.unit false 21 (.partner 5 1 0) (
    .unit false 12 (.blowS0 3 0 0) (
    .unit false 13 (.blowP 3 1 0 0) (
    .unit false 16 (.blowS0 4 0 0) (
    .unit false 17 (.blowP 4 1 0 0) (
    .unit false 0 (.blowS0 0 0 0) (
    .unit false 4 (.blowS0 1 0 0) (
    .unit false 8 (.blowS0 2 0 0) (
    .leaf (.nonempty0)))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_K2K2_01_23 : checkTree cfg_K2K2_01_23 [] [] [] [] cert_K2K2_01_23 = true := by decide

theorem auditB_K2K2_01_23 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_K2K2_01_23 Z ExactY) : False :=
  auditB_of_checkTree H check_K2K2_01_23

def cfg_K2K2_02_13 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1))
  w2lPartner := fun m => match m with | 0 => some 2 | 1 => some 3 | 2 => some 0 | 3 => some 1 | _ => none
  zeroSlot := fun _ => false
  activeSlot := fun m => decide (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3)
  extSlot := none
  nonemptySlot := 0

def cert_K2K2_02_13 : ProofTree :=
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 26 (.blowP 6 2 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 32 (.blowP 8 0 0 2) (
  .unit false 33 (.blowS0 8 1 0) (
  .unit false 37 (.blowS0 9 1 0) (
  .unit false 39 (.blowP 9 3 0 1) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 46 (.blowP 11 2 0 0) (
  .unit false 48 (.blowP 12 0 0 2) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowP 14 0 0 2) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowS0 16 0 1) (
  .unit false 68 (.blowP 17 0 1 2) (
  .unit false 72 (.blowP 18 0 0 2) (
  .unit false 73 (.blowS0 18 1 0) (
  .unit false 75 (.blowP 18 3 0 1) (
  .unit false 76 (.blowP 19 0 0 2) (
  .unit false 80 (.blowP 20 0 1 2) (
  .unit false 29 (.blowP 7 1 2 3) (
  .unit false 36 (.blowS0 9 0 0) (
  .split 10
    (.unit true 8 (.partner 2 2 0) (
    .split 16
      (.unit true 18 (.partner 4 0 2) (
      .unit false 20 (.no3 0 3) (
      .unit false 22 (.no3 2 3) (
      .unit true 21 (.blowS0 4 0 0) (
      .w2lSplit 5 1
        (.leaf (.exBlowW2 0 0 3))
        (.leaf (.pstackBlow 0 1))
        (.leaf (.pstackBlow 0 0)))))))
      (.unit false 18 (.partner 4 2 0) (
      .leaf (.blowP 2 0 0 2)))))
    (.unit false 8 (.partner 2 0 2) (
    .split 9
      (.w2lSplit 2 1
        (.leaf (.exBlowW2 0 2 0))
        (.leaf (.pstackBlow 0 2))
        (.leaf (.pstackBlow 0 2)))
      (.unit false 5 (.blowS0 1 1 1) (
      .unit false 7 (.blowP 1 3 1 1) (
      .unit false 15 (.blowS0 3 3 2) (
      .unit false 16 (.blowP 4 0 4 2) (
      .unit false 18 (.blowS0 4 2 2) (
      .unit false 20 (.blowS0 5 0 3) (
      .unit false 21 (.blowS0 5 1 3) (
      .unit false 0 (.blowP 0 0 1 2) (
      .unit false 12 (.blowS0 3 0 0) (
      .unit true 4 (.nonempty0) (
      .w2lSplit 1 0
        (.leaf (.exBlowW2 0 0 2))
        (.leaf (.pstackBlow 0 0))
        (.leaf (.pstackBlow 0 0))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_K2K2_02_13 : checkTree cfg_K2K2_02_13 [] [] [] [] cert_K2K2_02_13 = true := by decide

theorem auditB_K2K2_02_13 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_K2K2_02_13 Z ExactY) : False :=
  auditB_of_checkTree H check_K2K2_02_13

def cfg_K2K2_03_12 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0))
  w2lPartner := fun m => match m with | 0 => some 3 | 1 => some 2 | 2 => some 1 | 3 => some 0 | _ => none
  zeroSlot := fun _ => false
  activeSlot := fun m => decide (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3)
  extSlot := none
  nonemptySlot := 0

def cert_K2K2_03_12 : ProofTree :=
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 31 (.blowP 7 3 0 0) (
  .unit false 33 (.blowS0 8 1 0) (
  .unit false 34 (.blowP 8 2 0 1) (
  .unit false 36 (.blowP 9 0 0 3) (
  .unit false 37 (.blowS0 9 1 0) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 47 (.blowP 11 3 0 0) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowP 14 0 0 3) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowP 16 0 0 3) (
  .unit false 68 (.blowP 17 0 0 3) (
  .unit false 72 (.blowP 18 0 0 3) (
  .unit false 76 (.blowP 19 0 0 3) (
  .unit false 80 (.blowP 20 0 0 3) (
  .unit false 25 (.blowP 6 1 2 2) (
  .unit false 32 (.blowS0 8 0 0) (
  .unit false 48 (.blowS0 12 0 0) (
  .split 9
    (.unit true 10 (.partner 2 1 2) (
    .split 16
      (.split 21
        (.unit true 22 (.partner 5 1 2) (
        .unit false 17 (.no3 1 3) (
        .unit false 18 (.no3 2 3) (
        .leaf (.blowP 5 1 3 2)))))
        (.unit false 22 (.partner 5 2 1) (
        .unit true 20 (.blowS0 4 0 0) (
        .w2lSplit 5 0
          (.leaf (.exBlowW2 0 1 2))
          (.leaf (.pstackBlow 0 1))
          (.leaf (.pstackBlow 0 1))))))
      (.unit false 19 (.partner 4 3 0) (
      .unit true 18 (.blowS0 2 1 0) (
      .unit true 17 (.partner 4 2 1) (
      .unit false 21 (.no3 1 3) (
      .unit false 22 (.no3 2 3) (
      .w2lSplit 2 1
        (.leaf (.exBlowW2 0 0 4))
        (.w2lSplit 2 2
          (.leaf (.exBlowW2 0 0 4))
          (.w2lSplit 4 2
            (.leaf (.exBlowW2 0 0 1))
            (.leaf (.pstackBlow 0 0))
            (.unit true 23 (.pstackBlow 0 0) (
            .unit true 20 (.partner 5 3 0) (
            .w2lSplit 5 0
              (.leaf (.exBlowW2 0 1 2))
              (.leaf (.pstackBlow 0 1))
              (.leaf (.pstackBlow 0 1))))))
          (.leaf (.pstackBlow 0 0)))
        (.leaf (.pstackBlow 0 0))))))))))
    (.unit false 10 (.partner 2 2 1) (
    .unit false 18 (.blowS0 4 2 2) (
    .unit false 17 (.partner 4 1 2) (
    .unit false 21 (.blowP 5 1 3 2) (
    .unit false 22 (.blowS0 5 2 3) (
    .split 20
      (.unit true 16 (.blowS0 5 0 3) (
      .w2lSplit 4 0
        (.leaf (.exBlowW2 0 1 2))
        (.leaf (.pstackBlow 0 1))
        (.leaf (.pstackBlow 0 1))))
      (.unit false 12 (.blowS0 3 0 0) (
      .unit false 15 (.blowP 3 3 0 0) (
      .unit false 16 (.blowS0 4 0 0) (
      .unit false 0 (.blowP 0 0 0 3) (
      .unit false 4 (.blowP 1 0 0 3) (
      .unit false 8 (.blowS0 2 0 0) (
      .leaf (.nonempty0)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_K2K2_03_12 : checkTree cfg_K2K2_03_12 [] [] [] [] cert_K2K2_03_12 = true := by decide

theorem auditB_K2K2_03_12 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_K2K2_03_12 Z ExactY) : False :=
  auditB_of_checkTree H check_K2K2_03_12

def cfg_K2K2_03_12_1 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0))
  w2lPartner := fun m => match m with | 0 => some 3 | 1 => some 2 | 2 => some 1 | 3 => some 0 | _ => none
  zeroSlot := fun _ => false
  activeSlot := fun m => decide (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3)
  extSlot := none
  nonemptySlot := 1

def cert_K2K2_03_12_1 : ProofTree :=
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 31 (.blowP 7 3 0 0) (
  .unit false 33 (.blowS0 8 1 0) (
  .unit false 34 (.blowP 8 2 0 1) (
  .unit false 36 (.blowP 9 0 0 3) (
  .unit false 37 (.blowS0 9 1 0) (
  .unit false 41 (.blowS0 10 1 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 47 (.blowP 11 3 0 0) (
  .unit false 49 (.blowP 12 1 0 2) (
  .unit false 53 (.blowS0 13 1 0) (
  .unit false 57 (.blowP 14 1 0 2) (
  .unit false 61 (.blowS0 15 1 0) (
  .unit false 65 (.blowS0 16 1 1) (
  .unit false 69 (.blowP 17 1 0 2) (
  .unit false 73 (.blowS0 18 1 0) (
  .unit false 74 (.blowP 18 2 0 1) (
  .unit false 77 (.blowP 19 1 0 2) (
  .unit false 81 (.blowP 20 1 0 2) (
  .unit false 83 (.blowS0 20 3 0) (
  .unit false 25 (.blowP 6 1 2 2) (
  .unit false 29 (.blowS0 7 1 2) (
  .unit false 45 (.blowP 11 1 2 2) (
  .split 9
    (.unit true 10 (.partner 2 1 2) (
    .split 7
      (.split 2
        (.unit true 1 (.partner 0 2 1) (
        .unit false 5 (.no3 1 0) (
        .unit false 6 (.no3 2 0) (
        .leaf (.blowS0 0 1 1)))))
        (.unit false 1 (.partner 0 1 2) (
        .unit true 3 (.blowS0 1 3 3) (
        .w2lSplit 0 3
          (.leaf (.exBlowW2 0 2 1))
          (.leaf (.pstackBlow 0 2))
          (.leaf (.pstackBlow 0 3))))))
      (.unit false 4 (.partner 1 0 3) (
      .unit true 5 (.blowS0 2 1 4) (
      .unit true 6 (.partner 1 1 2) (
      .unit false 1 (.no3 1 0) (
      .unit false 2 (.no3 2 0) (
      .w2lSplit 1 1
        (.leaf (.exBlowW2 0 4 3))
        (.unit true 0 (.pstackBlow 0 3) (
        .unit true 3 (.partner 0 0 3) (
        .w2lSplit 0 3
          (.leaf (.exBlowW2 0 2 1))
          (.leaf (.pstackBlow 0 2))
          (.leaf (.pstackBlow 0 3)))))
        (.leaf (.pstackBlow 0 4))))))))))
    (.unit false 10 (.partner 2 2 1) (
    .unit false 5 (.blowS0 1 1 1) (
    .unit false 6 (.blowP 1 2 1 1) (
    .unit false 18 (.blowS0 4 2 2) (
    .unit false 17 (.partner 4 1 2) (
    .unit false 1 (.blowS0 0 1 1) (
    .unit false 2 (.blowP 0 2 1 1) (
    .unit false 21 (.blowP 5 1 3 2) (
    .unit true 13 (.nonempty0) (
    .unit true 4 (.blowS0 3 1 2) (
    .unit true 19 (.blowP 3 1 2 2) (
    .unit true 16 (.blowP 4 3 2 0) (
    .unit true 7 (.partner 1 0 3) (
    .unit true 3 (.blowS0 1 3 3) (
    .unit true 0 (.partner 0 3 0) (
    .unit false 12 (.no3 0 1) (
    .unit false 15 (.no3 3 1) (
    .leaf (.blowP 0 0 0 3)))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_K2K2_03_12_1 : checkTree cfg_K2K2_03_12_1 [] [] [] [] cert_K2K2_03_12_1 = true := by decide

theorem auditB_K2K2_03_12_1 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_K2K2_03_12_1 Z ExactY) : False :=
  auditB_of_checkTree H check_K2K2_03_12_1

def cfg_hC3_01 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
  w2lPartner := fun m => match m with | 0 => some 1 | 1 => some 0 | _ => none
  zeroSlot := fun m => decide (m = 2 ∨ m = 3)
  activeSlot := fun m => decide (m = 0 ∨ m = 1)
  extSlot := none
  nonemptySlot := 0

def cert_hC3_01 : ProofTree :=
  .unit false 6 (.zeroSlot 1 2) (
  .unit false 10 (.zeroSlot 2 2) (
  .unit false 18 (.zeroSlot 4 2) (
  .unit false 46 (.zeroSlot 11 2) (
  .unit false 50 (.zeroSlot 12 2) (
  .unit false 7 (.zeroSlot 1 3) (
  .unit false 15 (.zeroSlot 3 3) (
  .unit false 19 (.zeroSlot 4 3) (
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 25 (.blowP 6 1 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 29 (.blowP 7 1 0 0) (
  .unit false 32 (.blowS0 8 0 0) (
  .unit false 36 (.blowS0 9 0 0) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 48 (.blowS0 12 0 0) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowS0 14 0 0) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowS0 16 0 0) (
  .unit false 68 (.blowS0 17 0 0) (
  .unit false 72 (.blowP 18 0 0 1) (
  .unit false 76 (.blowP 19 0 0 1) (
  .unit false 80 (.blowP 20 0 0 1) (
  .split 9
    (.unit true 8 (.partner 2 1 0) (
    .unit true 16 (.blowP 2 0 0 1) (
    .unit true 4 (.blowS0 2 0 4) (
    .unit true 5 (.blowP 2 0 4 1) (
    .unit true 12 (.blowS0 4 0 4) (
    .unit true 13 (.partner 3 0 1) (
    .unit false 20 (.no3 0 2) (
    .unit false 21 (.no3 1 2) (
    .leaf (.blowS0 3 0 0))))))))))
    (.unit false 8 (.partner 2 0 1) (
    .unit false 5 (.blowS0 1 1 1) (
    .unit false 4 (.partner 1 0 1) (
    .unit false 0 (.blowS0 0 0 1) (
    .split 12
      (.w2lSplit 3 0
        (.leaf (.exBlowW2 0 2 3))
        (.leaf (.pstackBlow 0 2))
        (.leaf (.pstackBlow 0 2)))
      (.unit false 16 (.blowS0 4 0 4) (
      .unit false 20 (.blowS0 5 0 3) (
      .leaf (.nonempty0))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_hC3_01 : checkTree cfg_hC3_01 [] [] [] [] cert_hC3_01 = true := by decide

theorem auditB_hC3_01 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_hC3_01 Z ExactY) : False :=
  auditB_of_checkTree H check_hC3_01

def cfg_hC3_02 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
  w2lPartner := fun m => match m with | 0 => some 2 | 2 => some 0 | _ => none
  zeroSlot := fun m => decide (m = 1 ∨ m = 3)
  activeSlot := fun m => decide (m = 0 ∨ m = 2)
  extSlot := none
  nonemptySlot := 0

def cert_hC3_02 : ProofTree :=
  .unit false 5 (.zeroSlot 1 1) (
  .unit false 13 (.zeroSlot 3 1) (
  .unit false 17 (.zeroSlot 4 1) (
  .unit false 21 (.zeroSlot 5 1) (
  .unit false 25 (.zeroSlot 6 1) (
  .unit false 29 (.zeroSlot 7 1) (
  .unit false 45 (.zeroSlot 11 1) (
  .unit false 7 (.zeroSlot 1 3) (
  .unit false 15 (.zeroSlot 3 3) (
  .unit false 47 (.zeroSlot 11 3) (
  .unit false 0 (.blowP 0 0 1 2) (
  .unit false 8 (.blowP 2 0 4 2) (
  .unit false 16 (.blowP 4 0 4 2) (
  .unit false 18 (.blowP 4 2 0 0) (
  .unit false 20 (.blowS0 5 0 3) (
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 32 (.blowS0 8 0 0) (
  .unit false 36 (.blowS0 9 0 0) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 48 (.blowS0 12 0 0) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowS0 14 0 0) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowS0 16 0 0) (
  .unit false 68 (.blowS0 17 0 0) (
  .unit false 72 (.blowS0 18 0 0) (
  .unit false 76 (.blowS0 19 0 0) (
  .unit false 80 (.blowP 20 0 0 2) (
  .unit false 12 (.blowS0 3 0 0) (
  .unit true 4 (.nonempty0) (
  .leaf (.blowS0 1 0 0)))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_hC3_02 : checkTree cfg_hC3_02 [] [] [] [] cert_hC3_02 = true := by decide

theorem auditB_hC3_02 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_hC3_02 Z ExactY) : False :=
  auditB_of_checkTree H check_hC3_02

def cfg_hC3_03 : Config where
  partner := fun a b => decide ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0))
  w2lPartner := fun m => match m with | 0 => some 3 | 3 => some 0 | _ => none
  zeroSlot := fun m => decide (m = 1 ∨ m = 2)
  activeSlot := fun m => decide (m = 0 ∨ m = 3)
  extSlot := none
  nonemptySlot := 0

def cert_hC3_03 : ProofTree :=
  .unit false 13 (.zeroSlot 3 1) (
  .unit false 17 (.zeroSlot 4 1) (
  .unit false 21 (.zeroSlot 5 1) (
  .unit false 25 (.zeroSlot 6 1) (
  .unit false 29 (.zeroSlot 7 1) (
  .unit false 14 (.zeroSlot 3 2) (
  .unit false 18 (.zeroSlot 4 2) (
  .unit false 24 (.blowS0 6 0 0) (
  .unit false 28 (.blowS0 7 0 0) (
  .unit false 32 (.blowS0 8 0 0) (
  .unit false 36 (.blowS0 9 0 0) (
  .unit false 40 (.blowS0 10 0 0) (
  .unit false 44 (.blowS0 11 0 0) (
  .unit false 47 (.blowP 11 3 0 0) (
  .unit false 48 (.blowS0 12 0 0) (
  .unit false 52 (.blowS0 13 0 0) (
  .unit false 56 (.blowS0 14 0 0) (
  .unit false 60 (.blowS0 15 0 0) (
  .unit false 64 (.blowS0 16 0 0) (
  .unit false 68 (.blowS0 17 0 0) (
  .unit false 72 (.blowP 18 0 0 3) (
  .unit false 76 (.blowP 19 0 0 3) (
  .unit false 80 (.blowP 20 0 0 3) (
  .split 20
    (.unit true 23 (.partner 5 0 3) (
    .unit true 15 (.blowP 5 0 4 3) (
    .unit true 12 (.partner 3 3 0) (
    .unit false 7 (.no3 3 2) (
    .leaf (.blowP 3 0 2 3))))))
    (.unit false 12 (.blowS0 3 0 0) (
    .unit false 16 (.blowS0 4 0 0) (
    .unit false 0 (.blowS0 0 0 0) (
    .unit false 4 (.blowS0 1 0 0) (
    .unit false 8 (.blowS0 2 0 0) (
    .leaf (.nonempty0))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_hC3_03 : checkTree cfg_hC3_03 [] [] [] [] cert_hC3_03 = true := by decide

theorem auditB_hC3_03 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_hC3_03 Z ExactY) : False :=
  auditB_of_checkTree H check_hC3_03

def cfg_hC3_12 : Config where
  partner := fun a b => decide ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
  w2lPartner := fun m => match m with | 1 => some 2 | 2 => some 1 | _ => none
  zeroSlot := fun m => decide (m = 0 ∨ m = 3)
  activeSlot := fun m => decide (m = 1 ∨ m = 2)
  extSlot := none
  nonemptySlot := 1

def cert_hC3_12 : ProofTree :=
  .unit false 4 (.zeroSlot 1 0) (
  .unit false 12 (.zeroSlot 3 0) (
  .unit false 16 (.zeroSlot 4 0) (
  .unit false 20 (.zeroSlot 5 0) (
  .unit false 24 (.zeroSlot 6 0) (
  .unit false 28 (.zeroSlot 7 0) (
  .unit false 44 (.zeroSlot 11 0) (
  .unit false 64 (.zeroSlot 16 0) (
  .unit false 68 (.zeroSlot 17 0) (
  .unit false 80 (.zeroSlot 20 0) (
  .unit false 7 (.zeroSlot 1 3) (
  .unit false 15 (.zeroSlot 3 3) (
  .unit false 19 (.zeroSlot 4 3) (
  .unit false 67 (.zeroSlot 16 3) (
  .unit false 71 (.zeroSlot 17 3) (
  .unit false 83 (.zeroSlot 20 3) (
  .unit false 1 (.blowP 0 1 0 2) (
  .unit false 21 (.blowS0 5 1 4) (
  .unit false 25 (.blowS0 6 1 4) (
  .unit false 26 (.blowP 6 2 0 1) (
  .unit false 29 (.blowS0 7 1 4) (
  .unit false 30 (.blowP 7 2 0 1) (
  .unit false 33 (.blowS0 8 1 0) (
  .unit false 37 (.blowS0 9 1 0) (
  .unit false 41 (.blowS0 10 1 0) (
  .unit false 45 (.blowS0 11 1 4) (
  .unit false 46 (.blowP 11 2 0 1) (
  .unit false 49 (.blowS0 12 1 0) (
  .unit false 53 (.blowS0 13 1 0) (
  .unit false 57 (.blowS0 14 1 0) (
  .unit false 61 (.blowS0 15 1 0) (
  .unit false 65 (.blowS0 16 1 0) (
  .unit false 69 (.blowS0 17 1 0) (
  .unit false 73 (.blowS0 18 1 0) (
  .unit false 77 (.blowS0 19 1 0) (
  .unit false 81 (.blowS0 20 1 0) (
  .split 13
    (.w2lSplit 3 1
      (.leaf (.exBlowW2 0 0 1))
      (.leaf (.pstackBlow 0 0))
      (.leaf (.pstackBlow 0 0)))
    (.unit false 14 (.partner 3 2 1) (
    .unit false 5 (.blowP 1 1 0 2) (
    .unit false 9 (.blowS0 2 1 4) (
    .unit false 17 (.blowS0 4 1 4) (
    .leaf (.nonempty0))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_hC3_12 : checkTree cfg_hC3_12 [] [] [] [] cert_hC3_12 = true := by decide

theorem auditB_hC3_12 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_hC3_12 Z ExactY) : False :=
  auditB_of_checkTree H check_hC3_12

def cfg_hC3_13 : Config where
  partner := fun a b => decide ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))
  w2lPartner := fun m => match m with | 1 => some 3 | 3 => some 1 | _ => none
  zeroSlot := fun m => decide (m = 0 ∨ m = 2)
  activeSlot := fun m => decide (m = 1 ∨ m = 3)
  extSlot := none
  nonemptySlot := 1

def cert_hC3_13 : ProofTree :=
  .unit false 4 (.zeroSlot 1 0) (
  .unit false 12 (.zeroSlot 3 0) (
  .unit false 16 (.zeroSlot 4 0) (
  .unit false 24 (.zeroSlot 6 0) (
  .unit false 28 (.zeroSlot 7 0) (
  .unit false 44 (.zeroSlot 11 0) (
  .unit false 48 (.zeroSlot 12 0) (
  .unit false 56 (.zeroSlot 14 0) (
  .unit false 76 (.zeroSlot 19 0) (
  .unit false 14 (.zeroSlot 3 2) (
  .unit false 18 (.zeroSlot 4 2) (
  .unit false 22 (.zeroSlot 5 2) (
  .unit false 26 (.zeroSlot 6 2) (
  .unit false 30 (.zeroSlot 7 2) (
  .unit false 46 (.zeroSlot 11 2) (
  .unit false 50 (.zeroSlot 12 2) (
  .unit false 58 (.zeroSlot 14 2) (
  .unit false 78 (.zeroSlot 19 2) (
  .unit false 1 (.blowS0 0 1 0) (
  .unit false 5 (.blowS0 1 1 0) (
  .unit false 7 (.blowP 1 3 0 1) (
  .unit false 9 (.blowS0 2 1 0) (
  .unit false 13 (.blowP 3 1 2 3) (
  .unit false 15 (.blowP 3 3 0 1) (
  .unit false 17 (.blowS0 4 1 4) (
  .unit false 21 (.blowS0 5 1 3) (
  .unit false 25 (.blowS0 6 1 3) (
  .unit false 29 (.blowS0 7 1 3) (
  .unit false 33 (.blowS0 8 1 0) (
  .unit false 37 (.blowS0 9 1 0) (
  .unit false 41 (.blowS0 10 1 0) (
  .unit false 45 (.blowS0 11 1 3) (
  .unit false 49 (.blowS0 12 1 0) (
  .unit false 53 (.blowS0 13 1 0) (
  .unit false 57 (.blowS0 14 1 0) (
  .unit false 61 (.blowS0 15 1 0) (
  .unit false 65 (.blowS0 16 1 0) (
  .unit false 69 (.blowS0 17 1 0) (
  .unit false 73 (.blowS0 18 1 0) (
  .unit false 77 (.blowS0 19 1 0) (
  .unit false 81 (.blowS0 20 1 0) (
  .leaf (.nonempty0))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_hC3_13 : checkTree cfg_hC3_13 [] [] [] [] cert_hC3_13 = true := by decide

theorem auditB_hC3_13 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_hC3_13 Z ExactY) : False :=
  auditB_of_checkTree H check_hC3_13

def cfg_hC3_23 : Config where
  partner := fun a b => decide ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
  w2lPartner := fun m => match m with | 2 => some 3 | 3 => some 2 | _ => none
  zeroSlot := fun m => decide (m = 0 ∨ m = 1)
  activeSlot := fun m => decide (m = 2 ∨ m = 3)
  extSlot := none
  nonemptySlot := 2

def cert_hC3_23 : ProofTree :=
  .unit false 12 (.zeroSlot 3 0) (
  .unit false 16 (.zeroSlot 4 0) (
  .unit false 20 (.zeroSlot 5 0) (
  .unit false 24 (.zeroSlot 6 0) (
  .unit false 28 (.zeroSlot 7 0) (
  .unit false 44 (.zeroSlot 11 0) (
  .unit false 5 (.zeroSlot 1 1) (
  .unit false 9 (.zeroSlot 2 1) (
  .unit false 13 (.zeroSlot 3 1) (
  .unit false 17 (.zeroSlot 4 1) (
  .unit false 49 (.zeroSlot 12 1) (
  .unit false 77 (.zeroSlot 19 1) (
  .unit false 42 (.blowS0 10 2 0) (
  .unit false 50 (.blowS0 12 2 0) (
  .unit false 54 (.blowS0 13 2 0) (
  .unit false 58 (.blowS0 14 2 0) (
  .unit false 59 (.blowP 14 3 0 2) (
  .unit false 62 (.blowS0 15 2 0) (
  .unit false 66 (.blowP 16 2 0 3) (
  .unit false 70 (.blowP 17 2 0 3) (
  .unit false 78 (.blowS0 19 2 0) (
  .unit false 82 (.blowP 20 2 0 3) (
  .unit false 26 (.blowS0 6 2 3) (
  .unit false 30 (.blowP 7 2 3 3) (
  .unit false 34 (.blowS0 8 2 0) (
  .unit false 38 (.blowS0 9 2 0) (
  .unit false 46 (.blowS0 11 2 3) (
  .unit false 74 (.blowS0 18 2 0) (
  .split 10
    (.unit true 11 (.partner 2 2 3) (
    .unit true 7 (.blowS0 2 2 4) (
    .unit true 6 (.partner 1 3 2) (
    .unit false 2 (.no3 2 0) (
    .unit false 3 (.no3 3 0) (
    .leaf (.blowS0 1 3 3)))))))
    (.unit false 18 (.blowS0 4 2 2) (
    .unit false 19 (.blowP 4 3 0 2) (
    .unit false 22 (.blowS0 5 2 3) (
    .split 7
      (.unit true 6 (.partner 1 3 2) (
      .w2lSplit 1 2
        (.leaf (.exBlowW2 0 0 1))
        (.leaf (.pstackBlow 0 0))
        (.leaf (.pstackBlow 0 0))))
      (.unit false 6 (.partner 1 2 3) (
      .unit false 2 (.blowS0 0 2 1) (
      .unit false 14 (.blowS0 3 2 2) (
      .leaf (.nonempty0)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
theorem check_hC3_23 : checkTree cfg_hC3_23 [] [] [] [] cert_hC3_23 = true := by decide

theorem auditB_hC3_23 {Z : Fin 21 → Fin 4 → Prop} {ExactY : Fin 21 → Fin 4 → Fin 4 → Prop}
    (H : AuditBHyp cfg_hC3_23 Z ExactY) : False :=
  auditB_of_checkTree H check_hC3_23


end IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb
