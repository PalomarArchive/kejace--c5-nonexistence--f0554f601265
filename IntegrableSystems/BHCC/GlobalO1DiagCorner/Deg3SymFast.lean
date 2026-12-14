module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine

/-!
# Fast Pure-`Nat` Mod-3 Checker for `Deg3Sym` (`checkDeg3SymFastChunk`)

Accelerates kernel verification of `Deg3Sym` chunks by ~50x without modifying `PairCertEngine.lean`:
1. Evaluates `computeForcing3Raw` purely in `Nat` modulo 3 using pre-reduced static `W_10` sparse
   tables (`w10BasisM3`, `w10Grad15M3`, `w10Grad5M3`).
2. Exploits the fact that `antiUp2` is supported on ONLY the 5 vertices `{0, 1, 2, 4, 8}`,
   reducing `evalBilinSparse` from 80 `Int` ops per `(a, b)` pair to 5 `Nat` ops!
3. Proves `checkDeg3SymChunk_of_fast`: `checkDeg3SymFastChunk = true → checkDeg3SymChunk = true`,
   so every `Deg3Sym_C*` chunk discharges the exact `checkDeg3SymChunk` theorem required by
   `deg3_sym_and_W10_kill_of_chunks`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.Deg3SymFast

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

def toMod3 (x : Int) : Nat := (x.emod 3).toNat

def spToM3 (sp : List (Nat × Nat × Int)) : List (Nat × Nat × Nat) :=
  sp.filterMap fun (p, q, c) ↦
    let m := toMod3 c
    if m == 0 then none else some (p, q, m)

def gradToM3 (sp : List (Nat × Int)) : List (Nat × Nat) :=
  sp.filterMap fun (u, c) ↦
    let m := toMod3 c
    if m == 0 then none else some (u, m)

def gradAtM3 (v : Nat) (sp : List (Nat × Nat × Int)) : List (Nat × Nat) :=
  sp.flatMap fun (p, q, c) ↦
    let m := toMod3 c
    if m == 0 then []
    else (if p == v then [(q, m)] else []) ++ (if q == v then [(p, m)] else [])

def w10BasisM3 : List (List (Nat × Nat × Nat)) := [
  [(0, 2, 1), (0, 13, 1), (1, 4, 1), (1, 5, 2), (1, 7, 1), (1, 8, 1), (1, 9, 2), (1, 11, 1), (1, 12, 2), (1, 13, 1), (1, 14, 1), (1, 15, 2), (2, 3, 2), (2, 5, 2), (2, 6, 2), (2, 7, 1), (2, 9, 2), (2, 10, 2), (2, 11, 1), (2, 12, 2), (2, 13, 2), (2, 14, 1), (3, 6, 1), (3, 7, 1), (3, 10, 1), (3, 11, 1), (3, 13, 1), (3, 14, 1), (3, 15, 1), (4, 5, 2), (4, 7, 1), (4, 8, 1), (4, 9, 2), (4, 11, 1), (4, 12, 2), (4, 13, 1), (4, 14, 1), (4, 15, 2), (5, 7, 2), (5, 8, 2), (5, 9, 1), (5, 11, 2), (5, 12, 1), (5, 13, 1), (5, 14, 2), (5, 15, 1), (6, 7, 1), (6, 10, 1), (6, 11, 1), (6, 13, 1), (6, 14, 1), (6, 15, 1), (7, 8, 1), (7, 9, 2), (7, 10, 1), (7, 11, 2), (7, 12, 2), (7, 13, 1), (7, 14, 2), (8, 9, 2), (8, 11, 1), (8, 12, 2), (8, 13, 1), (8, 14, 1), (8, 15, 2), (9, 11, 2), (9, 12, 1), (9, 13, 1), (9, 14, 2), (9, 15, 1), (10, 11, 1), (10, 13, 1), (10, 14, 1), (10, 15, 1), (11, 12, 2), (11, 13, 1), (11, 14, 2), (12, 13, 1), (12, 14, 2), (12, 15, 1), (13, 14, 1), (13, 15, 1)],
  [(0, 3, 1), (0, 13, 2), (0, 14, 2), (0, 15, 1), (1, 3, 1), (1, 4, 1), (1, 5, 1), (1, 6, 1), (1, 7, 1), (1, 8, 1), (1, 9, 1), (1, 10, 1), (1, 11, 1), (1, 12, 2), (1, 13, 1), (1, 14, 1), (2, 3, 1), (2, 4, 1), (2, 5, 1), (2, 6, 1), (2, 7, 1), (2, 8, 1), (2, 9, 1), (2, 10, 1), (2, 11, 1), (2, 12, 2), (2, 13, 1), (2, 14, 1), (3, 12, 2), (3, 13, 1), (3, 14, 1), (4, 5, 1), (4, 6, 1), (4, 7, 2), (4, 8, 1), (4, 9, 2), (4, 10, 2), (4, 12, 1), (4, 13, 1), (4, 14, 1), (4, 15, 1), (5, 6, 2), (5, 8, 2), (5, 11, 1), (6, 8, 2), (6, 11, 1), (7, 9, 1), (7, 10, 1), (7, 11, 2), (7, 12, 2), (7, 13, 2), (7, 14, 2), (7, 15, 2), (8, 9, 1), (8, 10, 1), (8, 11, 2), (8, 12, 1), (8, 13, 1), (8, 14, 1), (8, 15, 1), (9, 10, 2), (11, 12, 2), (11, 13, 2), (11, 14, 2), (11, 15, 2), (12, 15, 1), (13, 14, 1), (13, 15, 2), (14, 15, 2)],
  [(0, 4, 1), (0, 11, 1), (1, 3, 2), (1, 4, 2), (1, 6, 2), (1, 7, 1), (1, 9, 2), (1, 10, 1), (1, 11, 1), (1, 12, 2), (1, 13, 1), (1, 15, 2), (2, 3, 2), (2, 4, 2), (2, 5, 2), (2, 7, 1), (2, 9, 1), (2, 10, 2), (2, 11, 1), (2, 12, 2), (2, 14, 1), (2, 15, 2), (3, 4, 1), (3, 8, 1), (3, 9, 1), (3, 10, 1), (3, 11, 2), (3, 12, 2), (3, 13, 2), (3, 14, 2), (3, 15, 2), (4, 5, 2), (4, 6, 2), (4, 7, 1), (4, 8, 2), (4, 9, 1), (4, 10, 1), (4, 11, 1), (4, 12, 2), (4, 13, 1), (4, 14, 1), (5, 6, 1), (5, 7, 2), (5, 8, 2), (5, 10, 2), (5, 11, 1), (5, 12, 1), (5, 13, 2), (5, 14, 1), (5, 15, 2), (6, 7, 2), (6, 8, 2), (6, 9, 2), (6, 11, 1), (6, 12, 1), (6, 13, 1), (6, 14, 2), (6, 15, 2), (7, 9, 2), (7, 10, 2), (7, 11, 2), (7, 12, 1), (7, 15, 2), (8, 9, 2), (8, 10, 2), (8, 11, 1), (8, 13, 1), (8, 14, 1), (8, 15, 2), (9, 10, 1), (9, 11, 2), (9, 14, 2), (9, 15, 2), (10, 11, 2), (10, 13, 2), (10, 15, 2), (11, 12, 1), (11, 13, 2), (11, 14, 2), (12, 13, 2), (12, 14, 2), (12, 15, 2), (13, 15, 2), (14, 15, 2)],
  [(0, 5, 1), (0, 11, 2), (0, 14, 2), (0, 15, 1), (1, 3, 1), (1, 4, 2), (1, 5, 1), (1, 7, 1), (1, 9, 1), (1, 10, 1), (1, 11, 1), (1, 13, 1), (2, 3, 1), (2, 5, 2), (2, 6, 1), (2, 7, 2), (2, 9, 1), (2, 10, 1), (2, 11, 1), (2, 12, 1), (2, 13, 2), (2, 14, 1), (2, 15, 1), (3, 6, 2), (3, 7, 1), (3, 8, 1), (3, 11, 1), (3, 12, 2), (3, 13, 1), (3, 15, 1), (4, 5, 1), (4, 6, 1), (4, 7, 1), (4, 10, 1), (4, 12, 1), (4, 13, 1), (4, 14, 1), (5, 7, 1), (5, 8, 2), (5, 10, 1), (5, 11, 1), (5, 13, 1), (5, 14, 1), (5, 15, 1), (6, 7, 1), (6, 8, 1), (6, 9, 2), (6, 13, 1), (6, 14, 1), (6, 15, 1), (7, 8, 2), (7, 9, 1), (7, 10, 2), (7, 12, 1), (7, 15, 1), (8, 9, 1), (8, 10, 1), (8, 11, 1), (8, 12, 1), (8, 13, 2), (8, 14, 1), (8, 15, 1), (9, 11, 1), (9, 12, 2), (9, 13, 1), (9, 15, 1), (10, 11, 1), (10, 13, 2), (10, 14, 1), (10, 15, 2), (11, 14, 2), (11, 15, 1), (12, 13, 1), (12, 14, 1), (12, 15, 1), (13, 15, 1), (14, 15, 1)],
  [(0, 6, 1), (0, 11, 2), (0, 13, 2), (1, 3, 1), (1, 5, 1), (1, 6, 1), (1, 7, 1), (1, 9, 1), (1, 15, 1), (2, 3, 1), (2, 4, 2), (2, 5, 2), (2, 6, 1), (2, 10, 1), (2, 12, 2), (2, 13, 1), (3, 4, 2), (3, 6, 1), (3, 7, 1), (3, 9, 1), (3, 10, 1), (3, 11, 1), (3, 12, 2), (3, 13, 2), (3, 15, 1), (4, 5, 1), (4, 6, 1), (4, 10, 2), (4, 11, 1), (4, 12, 1), (5, 6, 1), (5, 7, 1), (5, 9, 1), (5, 10, 2), (5, 11, 2), (5, 12, 1), (5, 13, 1), (5, 15, 1), (6, 7, 1), (6, 8, 1), (6, 9, 1), (6, 10, 1), (6, 12, 1), (6, 14, 1), (6, 15, 1), (7, 9, 1), (7, 15, 1), (8, 9, 1), (8, 10, 1), (8, 12, 1), (8, 14, 1), (8, 15, 1), (9, 10, 1), (9, 11, 1), (9, 12, 1), (9, 13, 1), (9, 14, 1), (9, 15, 2), (10, 11, 1), (10, 13, 2), (10, 14, 1), (10, 15, 1), (11, 12, 2), (11, 13, 2), (11, 15, 1), (12, 13, 1), (12, 14, 1), (12, 15, 1), (13, 15, 1), (14, 15, 1)],
  [(0, 7, 1), (0, 11, 1), (0, 13, 1), (0, 14, 1), (1, 3, 2), (1, 5, 2), (1, 6, 2), (1, 7, 2), (1, 9, 2), (1, 10, 2), (1, 11, 2), (1, 12, 2), (1, 13, 2), (1, 14, 2), (2, 3, 2), (2, 5, 2), (2, 6, 2), (2, 7, 2), (2, 9, 2), (2, 10, 2), (2, 11, 2), (2, 12, 2), (2, 13, 2), (2, 14, 2), (3, 4, 2), (3, 7, 2), (3, 8, 2), (3, 11, 2), (3, 13, 2), (3, 14, 2), (3, 15, 2), (4, 5, 2), (4, 6, 2), (4, 7, 2), (4, 9, 2), (4, 10, 2), (4, 11, 2), (4, 12, 2), (4, 13, 2), (4, 14, 2), (5, 7, 2), (5, 8, 2), (5, 11, 2), (5, 13, 2), (5, 14, 2), (5, 15, 2), (6, 7, 2), (6, 8, 2), (6, 11, 2), (6, 13, 2), (6, 14, 2), (6, 15, 2), (7, 8, 2), (7, 9, 2), (7, 10, 2), (7, 12, 2), (7, 15, 2), (8, 9, 2), (8, 10, 2), (8, 11, 2), (8, 12, 2), (8, 13, 2), (8, 14, 2), (9, 11, 2), (9, 13, 2), (9, 14, 2), (9, 15, 2), (10, 11, 2), (10, 13, 2), (10, 14, 2), (10, 15, 2), (11, 12, 2), (11, 15, 2), (12, 13, 2), (12, 14, 2), (12, 15, 2), (13, 15, 2), (14, 15, 2)],
  [(0, 8, 1), (0, 11, 2), (0, 13, 2), (0, 14, 2), (0, 15, 1), (1, 8, 2), (1, 9, 1), (1, 10, 1), (1, 12, 1), (1, 15, 2), (2, 8, 2), (2, 9, 1), (2, 10, 1), (2, 12, 1), (2, 15, 2), (3, 9, 2), (3, 10, 2), (3, 11, 1), (3, 12, 2), (3, 13, 1), (3, 14, 1), (4, 8, 2), (4, 9, 1), (4, 10, 1), (4, 12, 1), (4, 15, 2), (5, 9, 2), (5, 10, 2), (5, 11, 1), (5, 12, 2), (5, 13, 1), (5, 14, 1), (6, 9, 2), (6, 10, 2), (6, 11, 1), (6, 12, 2), (6, 13, 1), (6, 14, 1), (7, 8, 1), (7, 11, 2), (7, 13, 2), (7, 14, 2), (7, 15, 1)],
  [(0, 9, 1), (0, 11, 1), (0, 13, 1), (0, 15, 1), (1, 8, 2), (1, 10, 2), (1, 12, 2), (1, 14, 2), (2, 9, 1), (2, 11, 1), (2, 13, 1), (2, 15, 1), (3, 8, 2), (3, 10, 2), (3, 12, 2), (3, 14, 2), (4, 9, 1), (4, 11, 1), (4, 13, 1), (4, 15, 1), (5, 8, 2), (5, 10, 2), (5, 12, 2), (5, 14, 2), (6, 9, 1), (6, 11, 1), (6, 13, 1), (6, 15, 1), (7, 8, 2), (7, 10, 2), (7, 12, 2), (7, 14, 2)],
  [(0, 10, 1), (0, 11, 1), (0, 14, 1), (0, 15, 1), (1, 10, 1), (1, 11, 1), (1, 14, 1), (1, 15, 1), (2, 8, 2), (2, 9, 2), (2, 12, 2), (2, 13, 2), (3, 8, 2), (3, 9, 2), (3, 12, 2), (3, 13, 2), (4, 10, 1), (4, 11, 1), (4, 14, 1), (4, 15, 1), (5, 10, 1), (5, 11, 1), (5, 14, 1), (5, 15, 1), (6, 8, 2), (6, 9, 2), (6, 12, 2), (6, 13, 2), (7, 8, 2), (7, 9, 2), (7, 12, 2), (7, 13, 2)],
  [(0, 12, 1), (0, 13, 1), (0, 14, 1), (0, 15, 1), (1, 12, 1), (1, 13, 1), (1, 14, 1), (1, 15, 1), (2, 12, 1), (2, 13, 1), (2, 14, 1), (2, 15, 1), (3, 12, 1), (3, 13, 1), (3, 14, 1), (3, 15, 1), (4, 8, 2), (4, 9, 2), (4, 10, 2), (4, 11, 2), (5, 8, 2), (5, 9, 2), (5, 10, 2), (5, 11, 2), (6, 8, 2), (6, 9, 2), (6, 10, 2), (6, 11, 2), (7, 8, 2), (7, 9, 2), (7, 10, 2), (7, 11, 2)]
]

def w10Grad15M3 : List (List (Nat × Nat)) := [
  [(1, 2), (3, 1), (4, 2), (5, 1), (6, 1), (8, 2), (9, 1), (10, 1), (12, 1), (13, 1)],
  [(0, 1), (4, 1), (7, 2), (8, 1), (11, 2), (12, 1), (13, 2), (14, 2)],
  [(1, 2), (2, 2), (3, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (12, 2), (13, 2), (14, 2)],
  [(0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 2), (11, 1), (12, 1), (13, 1), (14, 1)],
  [(1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1)],
  [(3, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2)],
  [(0, 1), (1, 2), (2, 2), (4, 2), (7, 1)],
  [(0, 1), (2, 1), (4, 1), (6, 1)],
  [(0, 1), (1, 1), (4, 1), (5, 1)],
  [(0, 1), (1, 1), (2, 1), (3, 1)]
]

def w10Grad5M3 : List (List (List (Nat × Nat))) := [
  [[(2, 1), (13, 1)], [(4, 1), (5, 2), (7, 1), (8, 1), (9, 2), (11, 1), (12, 2), (13, 1), (14, 1), (15, 2)], [(0, 1), (3, 2), (5, 2), (6, 2), (7, 1), (9, 2), (10, 2), (11, 1), (12, 2), (13, 2), (14, 1)], [(1, 1), (5, 2), (7, 1), (8, 1), (9, 2), (11, 1), (12, 2), (13, 1), (14, 1), (15, 2)], [(1, 1), (4, 1), (5, 2), (7, 1), (9, 2), (11, 1), (12, 2), (13, 1), (14, 1), (15, 2)]],
  [[(3, 1), (13, 2), (14, 2), (15, 1)], [(3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 2), (13, 1), (14, 1)], [(3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 2), (13, 1), (14, 1)], [(1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 2), (10, 2), (12, 1), (13, 1), (14, 1), (15, 1)], [(1, 1), (2, 1), (4, 1), (5, 2), (6, 2), (9, 1), (10, 1), (11, 2), (12, 1), (13, 1), (14, 1), (15, 1)]],
  [[(4, 1), (11, 1)], [(3, 2), (4, 2), (6, 2), (7, 1), (9, 2), (10, 1), (11, 1), (12, 2), (13, 1), (15, 2)], [(3, 2), (4, 2), (5, 2), (7, 1), (9, 1), (10, 2), (11, 1), (12, 2), (14, 1), (15, 2)], [(0, 1), (1, 2), (2, 2), (3, 1), (5, 2), (6, 2), (7, 1), (8, 2), (9, 1), (10, 1), (11, 1), (12, 2), (13, 1), (14, 1)], [(3, 1), (4, 2), (5, 2), (6, 2), (9, 2), (10, 2), (11, 1), (13, 1), (14, 1), (15, 2)]],
  [[(5, 1), (11, 2), (14, 2), (15, 1)], [(3, 1), (4, 2), (5, 1), (7, 1), (9, 1), (10, 1), (11, 1), (13, 1)], [(3, 1), (5, 2), (6, 1), (7, 2), (9, 1), (10, 1), (11, 1), (12, 1), (13, 2), (14, 1), (15, 1)], [(1, 2), (5, 1), (6, 1), (7, 1), (10, 1), (12, 1), (13, 1), (14, 1)], [(3, 1), (5, 2), (6, 1), (7, 2), (9, 1), (10, 1), (11, 1), (12, 1), (13, 2), (14, 1), (15, 1)]],
  [[(6, 1), (11, 2), (13, 2)], [(3, 1), (5, 1), (6, 1), (7, 1), (9, 1), (15, 1)], [(3, 1), (4, 2), (5, 2), (6, 1), (10, 1), (12, 2), (13, 1)], [(2, 2), (3, 2), (5, 1), (6, 1), (10, 2), (11, 1), (12, 1)], [(6, 1), (9, 1), (10, 1), (12, 1), (14, 1), (15, 1)]],
  [[(7, 1), (11, 1), (13, 1), (14, 1)], [(3, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2)], [(3, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2)], [(3, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2)], [(3, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2)]],
  [[(8, 1), (11, 2), (13, 2), (14, 2), (15, 1)], [(8, 2), (9, 1), (10, 1), (12, 1), (15, 2)], [(8, 2), (9, 1), (10, 1), (12, 1), (15, 2)], [(8, 2), (9, 1), (10, 1), (12, 1), (15, 2)], [(0, 1), (1, 2), (2, 2), (4, 2), (7, 1)]],
  [[(9, 1), (11, 1), (13, 1), (15, 1)], [(8, 2), (10, 2), (12, 2), (14, 2)], [(9, 1), (11, 1), (13, 1), (15, 1)], [(9, 1), (11, 1), (13, 1), (15, 1)], [(1, 2), (3, 2), (5, 2), (7, 2)]],
  [[(10, 1), (11, 1), (14, 1), (15, 1)], [(10, 1), (11, 1), (14, 1), (15, 1)], [(8, 2), (9, 2), (12, 2), (13, 2)], [(10, 1), (11, 1), (14, 1), (15, 1)], [(2, 2), (3, 2), (6, 2), (7, 2)]],
  [[(12, 1), (13, 1), (14, 1), (15, 1)], [(12, 1), (13, 1), (14, 1), (15, 1)], [(12, 1), (13, 1), (14, 1), (15, 1)], [(8, 2), (9, 2), (10, 2), (11, 2)], [(4, 2), (5, 2), (6, 2), (7, 2)]]
]

theorem w10BasisM3_eq : w10BasisM3 = w10BasisSparse.map spToM3 := by decide +kernel
theorem w10Grad15M3_eq : w10Grad15M3 = w10Grad15Sparse.map gradToM3 := by decide +kernel
theorem w10Grad5M3_eq : w10Grad5M3 = w10BasisSparse.map (fun sp ↦ [0, 1, 2, 4, 8].map (fun v ↦ gradAtM3 v sp)) := by
  decide +kernel

def evalQuadM3 (sp : List (Nat × Nat × Nat)) (f : List Nat) : Nat :=
  (sp.foldl (fun acc (p, q, c) ↦ acc + c * f.getD p 0 * f.getD q 0) 0) % 3

def dotM3 (sp : List (Nat × Nat)) (f : List Nat) : Nat :=
  (sp.foldl (fun acc (u, c) ↦ acc + c * f.getD u 0) 0) % 3

def computeForcing3M3 (pt : List Int) : List (List (List Nat)) :=
  let lowTops := linLowerPlusTopsZ pt
  let lows3 : List (List Nat) := (List.range 5).map fun i ↦ (linLowerPlusFaceZ pt i).map toMod3
  let antiUs3 : List (List Nat) := (List.range 5).map fun i ↦
    (antiFaceZ (linUpperPlusFaceZ pt lowTops i)).map toMod3
  let low2 : List (List Nat) := lows3.map fun f ↦
    w10BasisM3.map fun sp ↦ (3 - evalQuadM3 sp f) % 3
  let low3 : List (List (List Nat)) := (lows3.zip low2).map fun (f, l2) ↦
    w10Grad15M3.map fun g15 ↦
      let gv := dotM3 g15 f
      l2.map fun l2b ↦ (gv * l2b) % 3
  let up3 : List (List (List Nat)) := (List.range 5).map fun i ↦
    let j0 := if 0 < i then 0 else 1
    let j1 := if 1 < i then 1 else 2
    let j2 := if 2 < i then 2 else 3
    let j3 := if 3 < i then 3 else 4
    let r0 := low2.getD j0 []
    let r1 := low2.getD j1 []
    let r2 := low2.getD j2 []
    let r3 := low2.getD j3 []
    let au := antiUs3.getD i []
    let vals5 : List (Nat × Nat × Nat × Nat × Nat) := (List.range 10).map fun b ↦
      let v1 := r0.getD b 0
      let v2 := r1.getD b 0
      let v4 := r2.getD b 0
      let v8 := r3.getD b 0
      let s4 := (v1 + v2 + v4 + v8) % 3
      let topVal := (evalQuadM3 (w10BasisM3.getD b []) au + (3 - s4)) % 3
      (topVal, v1, v2, v4, v8)
    w10Grad5M3.map fun g5 ↦
      let g0 := dotM3 (g5.getD 0 []) au
      let g1 := dotM3 (g5.getD 1 []) au
      let g2 := dotM3 (g5.getD 2 []) au
      let g4 := dotM3 (g5.getD 3 []) au
      let g8 := dotM3 (g5.getD 4 []) au
      vals5.map fun (t0, v1, v2, v4, v8) ↦
        (3 - (g0 * t0 + g1 * v1 + g2 * v2 + g4 * v4 + g8 * v8) % 3) % 3
  let l0 := low3.getD 0 []
  let u0 := up3.getD 0 []
  (List.range 5).map fun i ↦
    let li := low3.getD i []
    let ui := up3.getD i []
    (List.range 10).map fun a ↦
      let lia := li.getD a []; let l0a := l0.getD a []
      let uia := ui.getD a []; let u0a := u0.getD a []
      (List.range 10).map fun b ↦
        (lia.getD b 0 + (3 - l0a.getD b 0) + uia.getD b 0 + (3 - u0a.getD b 0)) % 3

def symForcing3EntryM3 (f1 f2 : List (List (List Nat))) (i a b : Nat) : Nat :=
  let t1 := f1.getD i []
  let t2 := f2.getD i []
  if a == b then
    ((t1.getD a []).getD a 0 + (t2.getD a []).getD a 0) % 3
  else
    ((t1.getD a []).getD b 0 + (t1.getD b []).getD a 0 +
     (t2.getD a []).getD b 0 + (t2.getD b []).getD a 0) % 3

def checkDeg3SymFastChunk (colMasks : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat))) : Bool :=
  let N := 614
  let qLim := 1 <<< (laneW * N)
  let qMask := repMask (laneMask - ((1 <<< 11) - 1)) N
  chunk.all fun (pt, sfs) ↦
    let lowTops := linLowerPlusTopsZ pt
    let l0 := evalMonomsBS 559 (packFaceMod3 (linLowerPlusFaceZ pt 0)) colMasks
    let u0 := evalMonomsBS 559 (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops 0))) colMasks
    let f1 := computeForcing3M3 pt
    let f2 := computeForcing3M3 (antiInitPtZ pt)
    sfs.all fun (rowIdx, faceIdx, q) ↦
      let li := evalMonomsBS 559 (packFaceMod3 (linLowerPlusFaceZ pt faceIdx)) colMasks
      let ui := evalMonomsBS 559 (packFaceMod3 (antiFaceZ (linUpperPlusFaceZ pt lowTops faceIdx))) colMasks
      let row559 := bsPairDefect4 559 false li l0 ui u0
      let f55 := listToBS (w10SymPairs55.map fun (a, b) ↦ symForcing3EntryM3 f1 f2 faceIdx a b)
      let row := bsConcat 559 row559 f55
      faceIdx < 5 && rowIdx < N && q < qLim && (q &&& qMask) == 0 &&
        (3 * q + (1 <<< (laneW * rowIdx)) == mulRowFour tables row.1 row.2 0)

/-! ## Soundness: `checkDeg3SymFastChunk = true → checkDeg3SymChunk = true` -/

private theorem toMod3_lt (x : Int) : toMod3 x < 3 := by
  unfold toMod3
  have h1 : 0 ≤ x.emod 3 := Int.emod_nonneg x (by decide)
  have h2 : x.emod 3 < 3 := Int.emod_lt_of_pos x (by decide)
  exact (Int.toNat_lt h1).mpr h2

private theorem toMod3_zero : toMod3 0 = 0 := rfl

private theorem coe_toMod3 (x : Int) : ((toMod3 x : Nat) : ZMod 3) = (x : ZMod 3) := by
  unfold toMod3
  have hnn : 0 ≤ x.emod 3 := Int.emod_nonneg x (by decide)
  have h1 : (((x.emod 3).toNat : Nat) : Int) = x.emod 3 := Int.toNat_of_nonneg hnn
  have h2 : (((x.emod 3).toNat : Nat) : ZMod 3) = ((x.emod 3 : Int) : ZMod 3) := by
    rw [← h1]; simp
  rw [h2]
  have hdiv : 3 * (x.ediv 3) + x.emod 3 = x := Int.mul_ediv_add_emod x 3
  have hcast := congrArg (Int.cast (R := ZMod 3)) hdiv
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, zero_add] at hcast
  exact hcast

private theorem eq_toMod3_of_zmod3 {x : Int} {n : Nat} (hn : n < 3)
    (heq : (n : ZMod 3) = (x : ZMod 3)) : n = toMod3 x := by
  have h : (n : ZMod 3) = (toMod3 x : ZMod 3) := heq.trans (coe_toMod3 x).symm
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt (toMod3_lt x)] at hval

private theorem coe_mod3 (n : Nat) : ((n % 3 : Nat) : ZMod 3) = (n : ZMod 3) := by
  have hdiv := Nat.div_add_mod n 3
  have hcast := congrArg (Nat.cast (R := ZMod 3)) hdiv
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, zero_add] at hcast
  exact hcast

private theorem coe_three_sub {n : Nat} (hn : n ≤ 3) : (((3 - n : Nat) : ZMod 3)) = -(n : ZMod 3) := by
  have h : (3 - n) + n = 3 := Nat.sub_add_cancel hn
  have hc := congrArg (Nat.cast (R := ZMod 3)) h
  push_cast at hc
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3] at hc
  exact eq_neg_of_add_eq_zero_left hc

private theorem getD_map_toMod3 (f : List Int) (u : Nat) :
    (f.map toMod3).getD u 0 = toMod3 (f.getD u 0) := by
  by_cases hu : u < f.length
  · simp [List.getD_eq_getElem?_getD, hu]
  · have hu' : ¬ u < (f.map toMod3).length := by simp [hu]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu),
      List.getElem?_eq_none (Nat.le_of_not_lt hu'), toMod3_zero]

private theorem foldl_nat_add_init {α : Type*} (ls : List α) (g : α → Nat) (init : Nat) :
    ls.foldl (fun acc x ↦ acc + g x) init = init + (ls.map g).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem foldl_int_add_init {α : Type*} (ls : List α) (g : α → Int) (init : Int) :
    ls.foldl (fun acc x ↦ acc + g x) init = init + (ls.map g).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private theorem evalQuadM3_lt (sp : List (Nat × Nat × Nat)) (f : List Nat) : evalQuadM3 sp f < 3 :=
  Nat.mod_lt _ (by decide)

private theorem evalQuadM3_spec (sp : List (Nat × Nat × Int)) (f : List Int) :
    ((evalQuadM3 (spToM3 sp) (f.map toMod3) : Nat) : ZMod 3) = (evalQuadSparse sp f : ZMod 3) := by
  unfold evalQuadM3 evalQuadSparse
  rw [coe_mod3, foldl_nat_add_init, foldl_int_add_init, Nat.zero_add, Int.zero_add]
  induction sp with
  | nil => simp [spToM3]
  | cons x tl ih =>
    rcases x with ⟨p, q, c⟩
    have hcons : spToM3 ((p, q, c) :: tl) =
        if toMod3 c == 0 then spToM3 tl else (p, q, toMod3 c) :: spToM3 tl := by
      unfold spToM3; simp only [List.filterMap_cons]; split_ifs <;> rfl
    rw [hcons]
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    by_cases hm : toMod3 c = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte]
      have hc0 : (c : ZMod 3) = 0 := by rw [← coe_toMod3, hm]; simp
      rw [ih]; push_cast; rw [hc0]; ring
    · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        Nat.cast_add]
      rw [ih]
      simp only [Nat.cast_mul, getD_map_toMod3, coe_toMod3, Int.cast_mul]

private theorem dotM3_spec (sp : List (Nat × Int)) (f : List Int) :
    ((dotM3 (gradToM3 sp) (f.map toMod3) : Nat) : ZMod 3) = (dotSparseInt sp f : ZMod 3) := by
  unfold dotM3 dotSparseInt
  rw [coe_mod3, foldl_nat_add_init, foldl_int_add_init, Nat.zero_add, Int.zero_add]
  induction sp with
  | nil => simp [gradToM3]
  | cons x tl ih =>
    rcases x with ⟨u, c⟩
    have hcons : gradToM3 ((u, c) :: tl) =
        if toMod3 c == 0 then gradToM3 tl else (u, toMod3 c) :: gradToM3 tl := by
      unfold gradToM3; simp only [List.filterMap_cons]; split_ifs <;> rfl
    rw [hcons]
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    by_cases hm : toMod3 c = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte]
      have hc0 : (c : ZMod 3) = 0 := by rw [← coe_toMod3, hm]; simp
      rw [ih]; push_cast; rw [hc0]; ring
    · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        Nat.cast_add]
      rw [ih]
      simp only [Nat.cast_mul, getD_map_toMod3, coe_toMod3, Int.cast_mul]

private theorem dotM3_append (l1 l2 : List (Nat × Nat)) (f : List Nat) :
    ((dotM3 (l1 ++ l2) f : Nat) : ZMod 3) = ((dotM3 l1 f : Nat) : ZMod 3) + ((dotM3 l2 f : Nat) : ZMod 3) := by
  unfold dotM3
  simp only [coe_mod3, foldl_nat_add_init, Nat.zero_add, List.map_append, List.sum_append, Nat.cast_add]

private theorem evalBilin5M3_spec (sp : List (Nat × Nat × Int)) (au au2 : List Int)
    (hsupp : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 8 → au2.getD k 0 = 0) :
    ((dotM3 (gradAtM3 0 sp) (au.map toMod3) * toMod3 (au2.getD 0 0) +
      dotM3 (gradAtM3 1 sp) (au.map toMod3) * toMod3 (au2.getD 1 0) +
      dotM3 (gradAtM3 2 sp) (au.map toMod3) * toMod3 (au2.getD 2 0) +
      dotM3 (gradAtM3 4 sp) (au.map toMod3) * toMod3 (au2.getD 4 0) +
      dotM3 (gradAtM3 8 sp) (au.map toMod3) * toMod3 (au2.getD 8 0) : Nat) : ZMod 3) =
      (evalBilinSparse sp au au2 : ZMod 3) := by
  unfold evalBilinSparse
  rw [foldl_int_add_init, Int.zero_add]
  induction sp with
  | nil => simp [gradAtM3, dotM3]
  | cons x tl ih =>
    rcases x with ⟨p, q, c⟩
    have hstep (v : Nat) :
        ((dotM3 (gradAtM3 v ((p, q, c) :: tl)) (au.map toMod3) : Nat) : ZMod 3) =
          (c : ZMod 3) * ((if p = v then (au.getD q 0 : ZMod 3) else 0) +
            (if q = v then (au.getD p 0 : ZMod 3) else 0)) +
          ((dotM3 (gradAtM3 v tl) (au.map toMod3) : Nat) : ZMod 3) := by
      simp only [gradAtM3, List.flatMap_cons]
      rw [dotM3_append]
      congr 1
      by_cases hm : toMod3 c = 0
      · simp only [hm, beq_self_eq_true, ↓reduceIte, dotM3, List.foldl_nil, Nat.zero_mod, Nat.cast_zero]
        have hc0 : (c : ZMod 3) = 0 := by rw [← coe_toMod3, hm]; simp
        rw [hc0, zero_mul]
      · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
        rw [dotM3_append]
        have h1 : ∀ a : Nat,
            ((dotM3 (if a == v then [(q, toMod3 c)] else []) (au.map toMod3) : Nat) : ZMod 3) =
              if a = v then (c : ZMod 3) * (au.getD q 0 : ZMod 3) else 0 := fun a ↦ by
          by_cases hav : a = v
          · rw [ite_eq_left (beq_iff_eq.mpr hav), ite_eq_left hav]
            unfold dotM3
            rw [List.foldl_cons, List.foldl_nil]; dsimp only
            rw [Nat.zero_add, coe_mod3, Nat.cast_mul, getD_map_toMod3, coe_toMod3, coe_toMod3]
          · rw [ite_eq_right (by rw [beq_false_of_ne hav]; exact Bool.false_ne_true), ite_eq_right hav]
            rfl
        have h2 : ∀ a : Nat,
            ((dotM3 (if a == v then [(p, toMod3 c)] else []) (au.map toMod3) : Nat) : ZMod 3) =
              if a = v then (c : ZMod 3) * (au.getD p 0 : ZMod 3) else 0 := fun a ↦ by
          by_cases hav : a = v
          · rw [ite_eq_left (beq_iff_eq.mpr hav), ite_eq_left hav]
            unfold dotM3
            rw [List.foldl_cons, List.foldl_nil]; dsimp only
            rw [Nat.zero_add, coe_mod3, Nat.cast_mul, getD_map_toMod3, coe_toMod3, coe_toMod3]
          · rw [ite_eq_right (by rw [beq_false_of_ne hav]; exact Bool.false_ne_true), ite_eq_right hav]
            rfl
        rw [h1 p, h2 q]; split_ifs <;> ring
    have hsel (idx : Nat) :
        (if idx = 0 then (au2.getD 0 0 : ZMod 3) else 0) +
        (if idx = 1 then (au2.getD 1 0 : ZMod 3) else 0) +
        (if idx = 2 then (au2.getD 2 0 : ZMod 3) else 0) +
        (if idx = 4 then (au2.getD 4 0 : ZMod 3) else 0) +
        (if idx = 8 then (au2.getD 8 0 : ZMod 3) else 0) = (au2.getD idx 0 : ZMod 3) := by
      by_cases h0 : idx = 0; · subst h0; simp
      by_cases h1 : idx = 1; · subst h1; simp
      by_cases h2 : idx = 2; · subst h2; simp
      by_cases h4 : idx = 4; · subst h4; simp
      by_cases h8 : idx = 8; · subst h8; simp
      rw [hsupp idx h0 h1 h2 h4 h8]
      simp [h0, h1, h2, h4, h8]
    simp only [Nat.cast_add, Nat.cast_mul, coe_toMod3] at ih ⊢
    rw [hstep 0, hstep 1, hstep 2, hstep 4, hstep 8]
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
    rw [← ih]
    have hp := hsel p; have hq := hsel q
    have hterm :
        (c : ZMod 3) * ((if p = 0 then (au.getD q 0 : ZMod 3) else 0) + (if q = 0 then (au.getD p 0 : ZMod 3) else 0)) * (au2.getD 0 0 : ZMod 3) +
        (c : ZMod 3) * ((if p = 1 then (au.getD q 0 : ZMod 3) else 0) + (if q = 1 then (au.getD p 0 : ZMod 3) else 0)) * (au2.getD 1 0 : ZMod 3) +
        (c : ZMod 3) * ((if p = 2 then (au.getD q 0 : ZMod 3) else 0) + (if q = 2 then (au.getD p 0 : ZMod 3) else 0)) * (au2.getD 2 0 : ZMod 3) +
        (c : ZMod 3) * ((if p = 4 then (au.getD q 0 : ZMod 3) else 0) + (if q = 4 then (au.getD p 0 : ZMod 3) else 0)) * (au2.getD 4 0 : ZMod 3) +
        (c : ZMod 3) * ((if p = 8 then (au.getD q 0 : ZMod 3) else 0) + (if q = 8 then (au.getD p 0 : ZMod 3) else 0)) * (au2.getD 8 0 : ZMod 3) =
        (c : ZMod 3) * ((au.getD p 0 : ZMod 3) * (au2.getD q 0 : ZMod 3) + (au2.getD p 0 : ZMod 3) * (au.getD q 0 : ZMod 3)) := by
      have hm1 : ∀ (a : Nat) (x : ZMod 3) (v : Nat),
          (if a = v then x else 0) * (au2.getD v 0 : ZMod 3) = x * (if a = v then (au2.getD v 0 : ZMod 3) else 0) := by
        intro a x v; split_ifs <;> ring
      calc _ = (c : ZMod 3) * ((au.getD q 0 : ZMod 3) *
              ((if p = 0 then (au2.getD 0 0 : ZMod 3) else 0) +
               (if p = 1 then (au2.getD 1 0 : ZMod 3) else 0) +
               (if p = 2 then (au2.getD 2 0 : ZMod 3) else 0) +
               (if p = 4 then (au2.getD 4 0 : ZMod 3) else 0) +
               (if p = 8 then (au2.getD 8 0 : ZMod 3) else 0)) +
            (au.getD p 0 : ZMod 3) *
              ((if q = 0 then (au2.getD 0 0 : ZMod 3) else 0) +
               (if q = 1 then (au2.getD 1 0 : ZMod 3) else 0) +
               (if q = 2 then (au2.getD 2 0 : ZMod 3) else 0) +
               (if q = 4 then (au2.getD 4 0 : ZMod 3) else 0) +
               (if q = 8 then (au2.getD 8 0 : ZMod 3) else 0))) := by
            simp only [add_mul, mul_add, mul_assoc, hm1]; ring
        _ = _ := by rw [hp, hq]; ring
    linear_combination hterm

private theorem getD_map_range {α : Type*} (f : Nat → α) (n m : Nat) (d : α) (hm : m < n) :
    ((List.range n).map f).getD m d = f m := by
  simp [List.getD_eq_getElem?_getD, hm]

private theorem getD_map {α β : Type*} (f : α → β) (l : List α) (m : Nat) (d1 : α) (d2 : β) (hm : m < l.length) :
    (l.map f).getD m d2 = f (l.getD m d1) := by
  simp [List.getD_eq_getElem?_getD, hm]

private theorem computeForcing3M3_spec (pt : List Int) (i : Fin 5) (a b : Fin 10) :
    ((((computeForcing3M3 pt).getD i.val []).getD a.val []).getD b.val 0) < 3 ∧
    (((((computeForcing3M3 pt).getD i.val []).getD a.val []).getD b.val 0 : Nat) : ZMod 3) =
      ((((computeForcing3Raw pt).getD i.val []).getD a.val []).getD b.val 0 : ZMod 3) := by
  have hw10_len : w10BasisSparse.length = 10 := by decide +kernel
  have hg15_len : w10Grad15Sparse.length = 10 := by decide +kernel
  have hbm3_len : w10BasisM3.length = 10 := by rw [w10BasisM3_eq, List.length_map, hw10_len]
  have hg15m3_len : w10Grad15M3.length = 10 := by rw [w10Grad15M3_eq, List.length_map, hg15_len]
  have hg5m3_len : w10Grad5M3.length = 10 := by rw [w10Grad5M3_eq, List.length_map, hw10_len]
  unfold computeForcing3M3 computeForcing3Raw
  dsimp only
  set lowTops := linLowerPlusTopsZ pt
  set lows := (List.range 5).map (linLowerPlusFaceZ pt)
  set antiUs := (List.range 5).map fun k ↦ antiFaceZ (linUpperPlusFaceZ pt lowTops k)
  set lows3 := (List.range 5).map fun k ↦ (linLowerPlusFaceZ pt k).map toMod3
  set antiUs3 := (List.range 5).map fun k ↦ (antiFaceZ (linUpperPlusFaceZ pt lowTops k)).map toMod3
  have hlows_get : ∀ k : Fin 5, lows.getD k.val [] = linLowerPlusFaceZ pt k.val := fun k ↦
    getD_map_range _ 5 k.val [] k.isLt
  have hantiUs_get : ∀ k : Fin 5, antiUs.getD k.val [] = antiFaceZ (linUpperPlusFaceZ pt lowTops k.val) := fun k ↦
    getD_map_range _ 5 k.val [] k.isLt
  have hlows3_get : ∀ k : Fin 5, lows3.getD k.val [] = (linLowerPlusFaceZ pt k.val).map toMod3 := fun k ↦
    getD_map_range _ 5 k.val [] k.isLt
  have hantiUs3_get : ∀ k : Fin 5, antiUs3.getD k.val [] = (antiFaceZ (linUpperPlusFaceZ pt lowTops k.val)).map toMod3 := fun k ↦
    getD_map_range _ 5 k.val [] k.isLt
  set low2Z := lows.map fun f ↦ w10BasisSparse.map fun sp ↦ -evalQuadSparse sp f
  set low2M := lows3.map fun f ↦ w10BasisM3.map fun sp ↦ (3 - evalQuadM3 sp f) % 3
  have hlow2Z_get : ∀ (k : Fin 5) (c : Fin 10),
      (low2Z.getD k.val []).getD c.val 0 = -evalQuadSparse (w10BasisSparse.getD c.val []) (linLowerPlusFaceZ pt k.val) := fun k c ↦ by
    dsimp only [low2Z]
    rw [getD_map _ lows k.val [] [] (by simp [lows, k.isLt]), hlows_get k,
        getD_map _ w10BasisSparse c.val [] 0 (hw10_len.symm ▸ c.isLt)]
  have hlow2M_get : ∀ (k : Fin 5) (c : Fin 10),
      (low2M.getD k.val []).getD c.val 0 =
        (3 - evalQuadM3 (spToM3 (w10BasisSparse.getD c.val [])) ((linLowerPlusFaceZ pt k.val).map toMod3)) % 3 := fun k c ↦ by
    dsimp only [low2M]
    rw [getD_map _ lows3 k.val [] [] (by simp [lows3, k.isLt]), hlows3_get k,
        getD_map _ w10BasisM3 c.val [] 0 (hbm3_len.symm ▸ c.isLt),
        w10BasisM3_eq, getD_map _ w10BasisSparse c.val [] [] (hw10_len.symm ▸ c.isLt)]
  have hlow2_mod3 : ∀ (k : Fin 5) (c : Fin 10),
      (((low2M.getD k.val []).getD c.val 0 : Nat) : ZMod 3) = (((low2Z.getD k.val []).getD c.val 0 : Int) : ZMod 3) := fun k c ↦ by
    rw [hlow2M_get k c, hlow2Z_get k c, coe_mod3,
        coe_three_sub (le_of_lt (evalQuadM3_lt _ _)), evalQuadM3_spec, Int.cast_neg]
  set low3Z := (lows.zip low2Z).map fun (f, l2) ↦
    w10Grad15Sparse.map fun g15 ↦ let gv := dotSparseInt g15 f; l2.map fun l2b ↦ gv * l2b
  set low3M := (lows3.zip low2M).map fun (f, l2) ↦
    w10Grad15M3.map fun g15 ↦ let gv := dotM3 g15 f; l2.map fun l2b ↦ (gv * l2b) % 3
  have hlow3_mod3 : ∀ (k : Fin 5) (a' b' : Fin 10),
      ((((low3M.getD k.val []).getD a'.val []).getD b'.val 0 : Nat) : ZMod 3) =
        ((((low3Z.getD k.val []).getD a'.val []).getD b'.val 0 : Int) : ZMod 3) := fun k a' b' ↦ by
    have hzlen : (lows.zip low2Z).length = 5 := by simp [lows, low2Z]
    have hmlen : (lows3.zip low2M).length = 5 := by simp [lows3, low2M]
    have hlow2Z_len : (low2Z.getD k.val []).length = 10 := by
      dsimp only [low2Z]; rw [getD_map _ lows k.val [] [] (by simp [lows, k.isLt]), List.length_map, hw10_len]
    have hlow2M_len : (low2M.getD k.val []).length = 10 := by
      dsimp only [low2M]; rw [getD_map _ lows3 k.val [] [] (by simp [lows3, k.isLt]), List.length_map, hbm3_len]
    have hzipZ : (lows.zip low2Z).getD k.val ([], []) = (lows.getD k.val [], low2Z.getD k.val []) := by
      simp [List.getD_eq_getElem?_getD, lows, low2Z, k.isLt]
    have hzipM : (lows3.zip low2M).getD k.val ([], []) = (lows3.getD k.val [], low2M.getD k.val []) := by
      simp [List.getD_eq_getElem?_getD, lows3, low2M, k.isLt]
    dsimp only [low3M, low3Z]
    rw [getD_map _ (lows3.zip low2M) k.val ([], []) [] (hmlen.symm ▸ k.isLt), hzipM, hlows3_get k,
        getD_map _ (lows.zip low2Z) k.val ([], []) [] (hzlen.symm ▸ k.isLt), hzipZ, hlows_get k,
        getD_map _ w10Grad15M3 a'.val [] [] (hg15m3_len.symm ▸ a'.isLt),
        getD_map _ w10Grad15Sparse a'.val [] [] (hg15_len.symm ▸ a'.isLt),
        getD_map _ (low2M.getD k.val []) b'.val 0 0 (hlow2M_len.symm ▸ b'.isLt),
        getD_map _ (low2Z.getD k.val []) b'.val 0 0 (hlow2Z_len.symm ▸ b'.isLt)]
    rw [w10Grad15M3_eq, getD_map _ w10Grad15Sparse a'.val [] [] (hg15_len.symm ▸ a'.isLt),
        coe_mod3, Nat.cast_mul, Int.cast_mul, dotM3_spec, hlow2_mod3 k b']
  set up3Z := (List.range 5).map fun k ↦
    let refs := upperWeight4Refs k
    let au := antiUs.getD k []
    let antiUp2 : List (List Int) := (List.range 10).map fun c ↦
      let s4 := refs.foldl (fun acc (_, j) ↦ acc + (low2Z.getD j []).getD c 0) 0
      let topVal := -s4 + evalQuadSparse (w10BasisSparse.getD c []) au
      (List.range 16).map fun v ↦
        let w := 15 - v
        if w == 15 then topVal
        else match refs.find? (fun p ↦ p.1 == w) with
          | some (_, j) => (low2Z.getD j []).getD c 0
          | none => 0
    w10BasisSparse.map fun spa ↦ antiUp2.map fun au2b ↦ -evalBilinSparse spa au au2b
  set up3M := (List.range 5).map fun k ↦
    let j0 := if 0 < k then 0 else 1
    let j1 := if 1 < k then 1 else 2
    let j2 := if 2 < k then 2 else 3
    let j3 := if 3 < k then 3 else 4
    let r0 := low2M.getD j0 []
    let r1 := low2M.getD j1 []
    let r2 := low2M.getD j2 []
    let r3 := low2M.getD j3 []
    let au := antiUs3.getD k []
    let vals5 : List (Nat × Nat × Nat × Nat × Nat) := (List.range 10).map fun c ↦
      let v1 := r0.getD c 0
      let v2 := r1.getD c 0
      let v4 := r2.getD c 0
      let v8 := r3.getD c 0
      let s4 := (v1 + v2 + v4 + v8) % 3
      let topVal := (evalQuadM3 (w10BasisM3.getD c []) au + (3 - s4)) % 3
      (topVal, v1, v2, v4, v8)
    w10Grad5M3.map fun g5 ↦
      let g0 := dotM3 (g5.getD 0 []) au
      let g1 := dotM3 (g5.getD 1 []) au
      let g2 := dotM3 (g5.getD 2 []) au
      let g4 := dotM3 (g5.getD 3 []) au
      let g8 := dotM3 (g5.getD 4 []) au
      vals5.map fun (t0, v1, v2, v4, v8) ↦
        (3 - (g0 * t0 + g1 * v1 + g2 * v2 + g4 * v4 + g8 * v8) % 3) % 3
  have hup3_mod3 : ∀ (k : Fin 5) (a' b' : Fin 10),
      ((((up3M.getD k.val []).getD a'.val []).getD b'.val 0 : Nat) : ZMod 3) =
        ((((up3Z.getD k.val []).getD a'.val []).getD b'.val 0 : Int) : ZMod 3) := fun k a' b' ↦ by
    have hM_step : (((up3M.getD k.val []).getD a'.val []).getD b'.val 0) =
        let j0 := if 0 < k.val then 0 else 1
        let j1 := if 1 < k.val then 1 else 2
        let j2 := if 2 < k.val then 2 else 3
        let j3 := if 3 < k.val then 3 else 4
        let v1 := (low2M.getD j0 []).getD b'.val 0
        let v2 := (low2M.getD j1 []).getD b'.val 0
        let v4 := (low2M.getD j2 []).getD b'.val 0
        let v8 := (low2M.getD j3 []).getD b'.val 0
        let s4 := (v1 + v2 + v4 + v8) % 3
        let au := antiUs3.getD k.val []
        let topVal := (evalQuadM3 (w10BasisM3.getD b'.val []) au + (3 - s4)) % 3
        let g5 := w10Grad5M3.getD a'.val []
        (3 - (dotM3 (g5.getD 0 []) au * topVal + dotM3 (g5.getD 1 []) au * v1 +
              dotM3 (g5.getD 2 []) au * v2 + dotM3 (g5.getD 3 []) au * v4 +
              dotM3 (g5.getD 4 []) au * v8) % 3) % 3 := by
      dsimp only [up3M]
      rw [getD_map_range _ 5 k.val [] k.isLt,
          getD_map _ w10Grad5M3 a'.val [] [] (hg5m3_len.symm ▸ a'.isLt),
          getD_map _ _ b'.val (0, 0, 0, 0, 0) 0 (by simp [b'.isLt]),
          getD_map_range _ 10 b'.val (0, 0, 0, 0, 0) b'.isLt]
    have hZ_step : (((up3Z.getD k.val []).getD a'.val []).getD b'.val 0) =
        let refs := upperWeight4Refs k.val
        let au := antiUs.getD k.val []
        let s4 := refs.foldl (fun acc (_, j) ↦ acc + (low2Z.getD j []).getD b'.val 0) 0
        let topVal := -s4 + evalQuadSparse (w10BasisSparse.getD b'.val []) au
        let au2 := (List.range 16).map fun v ↦
          let w := 15 - v
          if w == 15 then topVal
          else match refs.find? (fun p ↦ p.1 == w) with
            | some (_, j) => (low2Z.getD j []).getD b'.val 0
            | none => 0;
        -evalBilinSparse (w10BasisSparse.getD a'.val []) au au2 := by
      dsimp only [up3Z]
      rw [getD_map_range _ 5 k.val [] k.isLt,
          getD_map _ w10BasisSparse a'.val [] [] (hw10_len.symm ▸ a'.isLt),
          getD_map _ _ b'.val [] 0 (by simp [b'.isLt]),
          getD_map_range _ 10 b'.val [] b'.isLt]
    rw [hM_step, hZ_step]
    dsimp only
    rw [hantiUs_get k, hantiUs3_get k, w10Grad5M3_eq,
        getD_map _ w10BasisSparse a'.val [] [] (hw10_len.symm ▸ a'.isLt),
        w10BasisM3_eq, getD_map _ w10BasisSparse b'.val [] [] (hw10_len.symm ▸ b'.isLt)]
    set j0 : Fin 5 := ⟨if 0 < k.val then 0 else 1, by split_ifs <;> omega⟩
    set j1 : Fin 5 := ⟨if 1 < k.val then 1 else 2, by split_ifs <;> omega⟩
    set j2 : Fin 5 := ⟨if 2 < k.val then 2 else 3, by split_ifs <;> omega⟩
    set j3 : Fin 5 := ⟨if 3 < k.val then 3 else 4, by split_ifs <;> omega⟩
    set au := antiFaceZ (linUpperPlusFaceZ pt lowTops k.val)
    set s4Z := (upperWeight4Refs k.val).foldl (fun acc (_, j) ↦ acc + (low2Z.getD j []).getD b'.val 0) 0
    set topValZ := -s4Z + evalQuadSparse (w10BasisSparse.getD b'.val []) au
    set au2Z : List Int := (List.range 16).map fun v ↦
      let w := 15 - v
      if w == 15 then topValZ
      else match (upperWeight4Refs k.val).find? (fun p ↦ p.1 == w) with
        | some (_, j) => (low2Z.getD j []).getD b'.val 0
        | none => 0
    have hs4Z_eq : s4Z = (low2Z.getD j0.val []).getD b'.val 0 + (low2Z.getD j1.val []).getD b'.val 0 +
        (low2Z.getD j2.val []).getD b'.val 0 + (low2Z.getD j3.val []).getD b'.val 0 := by
      simp only [s4Z, upperWeight4Refs, List.foldl_cons, List.foldl_nil, zero_add, j0, j1, j2, j3]
    have hau2_supp : ∀ idx, idx ≠ 0 → idx ≠ 1 → idx ≠ 2 → idx ≠ 4 → idx ≠ 8 → au2Z.getD idx 0 = 0 := by
      intro idx h0 h1 h2 h4 h8
      by_cases h16 : idx < 16
      · rw [getD_map_range _ 16 idx 0 h16]
        dsimp only
        have hne15 : (15 - idx == 15) = false := beq_false_of_ne (by omega)
        have hfind : (upperWeight4Refs k.val).find? (fun p ↦ p.1 == 15 - idx) = none := by
          unfold upperWeight4Refs
          simp only [List.find?_cons, List.find?_nil]
          have c14 : (14 == 15 - idx) = false := beq_false_of_ne (by omega)
          have c13 : (13 == 15 - idx) = false := beq_false_of_ne (by omega)
          have c11 : (11 == 15 - idx) = false := beq_false_of_ne (by omega)
          have c7  : (7 == 15 - idx) = false := beq_false_of_ne (by omega)
          simp [c14, c13, c11, c7]
        simp [hne15, hfind]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [au2Z]; omega)]; rfl
    have hau2_0 : au2Z.getD 0 0 = topValZ := by
      rw [getD_map_range _ 16 0 0 (by decide)]; simp
    have hau2_1 : au2Z.getD 1 0 = (low2Z.getD j0.val []).getD b'.val 0 := by
      rw [getD_map_range _ 16 1 0 (by decide)]; simp [upperWeight4Refs, j0]
    have hau2_2 : au2Z.getD 2 0 = (low2Z.getD j1.val []).getD b'.val 0 := by
      rw [getD_map_range _ 16 2 0 (by decide)]; simp [upperWeight4Refs, j1]
    have hau2_4 : au2Z.getD 4 0 = (low2Z.getD j2.val []).getD b'.val 0 := by
      rw [getD_map_range _ 16 4 0 (by decide)]; simp [upperWeight4Refs, j2]
    have hau2_8 : au2Z.getD 8 0 = (low2Z.getD j3.val []).getD b'.val 0 := by
      rw [getD_map_range _ 16 8 0 (by decide)]; simp [upperWeight4Refs, j3]
    have hbil := evalBilin5M3_spec (w10BasisSparse.getD a'.val []) au au2Z hau2_supp
    rw [coe_mod3, coe_three_sub (le_of_lt (Nat.mod_lt _ (by decide))), coe_mod3, Int.cast_neg, ← hbil]
    congr 1
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      Nat.cast_add, Nat.cast_mul, coe_toMod3]
    have ht0 : (((evalQuadM3 (spToM3 (w10BasisSparse.getD b'.val [])) (au.map toMod3) +
        (3 - ((low2M.getD j0.val []).getD b'.val 0 + (low2M.getD j1.val []).getD b'.val 0 +
              (low2M.getD j2.val []).getD b'.val 0 + (low2M.getD j3.val []).getD b'.val 0) % 3)) % 3 : Nat) : ZMod 3) =
        (au2Z.getD 0 0 : ZMod 3) := by
      rw [hau2_0, coe_mod3, Nat.cast_add, coe_three_sub (le_of_lt (Nat.mod_lt _ (by decide))),
          coe_mod3, evalQuadM3_spec]
      simp only [Nat.cast_add, hlow2_mod3 j0 b', hlow2_mod3 j1 b', hlow2_mod3 j2 b', hlow2_mod3 j3 b']
      simp only [topValZ, hs4Z_eq, Int.cast_add, Int.cast_neg]; ring
    rw [ht0, hau2_1, hau2_2, hau2_4, hau2_8,
        show (low2M.getD (if 0 < k.val then 0 else 1) []).getD b'.val 0 = (low2M.getD j0.val []).getD b'.val 0 from rfl,
        show (low2M.getD (if 1 < k.val then 1 else 2) []).getD b'.val 0 = (low2M.getD j1.val []).getD b'.val 0 from rfl,
        show (low2M.getD (if 2 < k.val then 2 else 3) []).getD b'.val 0 = (low2M.getD j2.val []).getD b'.val 0 from rfl,
        show (low2M.getD (if 3 < k.val then 3 else 4) []).getD b'.val 0 = (low2M.getD j3.val []).getD b'.val 0 from rfl,
        hlow2_mod3 j0 b', hlow2_mod3 j1 b', hlow2_mod3 j2 b', hlow2_mod3 j3 b']
  have hM_get :
      (((computeForcing3M3 pt).getD i.val []).getD a.val []).getD b.val 0 =
      (((low3M.getD i.val []).getD a.val []).getD b.val 0 + (3 - ((low3M.getD 0 []).getD a.val []).getD b.val 0) +
       ((up3M.getD i.val []).getD a.val []).getD b.val 0 + (3 - ((up3M.getD 0 []).getD a.val []).getD b.val 0)) % 3 := by
    change ((((List.range 5).map fun idx ↦
        let li := low3M.getD idx []; let ui := up3M.getD idx []
        (List.range 10).map fun a' ↦
          let lia := li.getD a' []; let l0a := (low3M.getD 0 []).getD a' []
          let uia := ui.getD a' []; let u0a := (up3M.getD 0 []).getD a' []
          (List.range 10).map fun b' ↦
            (lia.getD b' 0 + (3 - l0a.getD b' 0) + uia.getD b' 0 + (3 - u0a.getD b' 0)) % 3).getD i.val []).getD a.val []).getD b.val 0 = _
    rw [getD_map_range _ 5 i.val [] i.isLt, getD_map_range _ 10 a.val [] a.isLt, getD_map_range _ 10 b.val 0 b.isLt]
  have hZ_get :
      (((computeForcing3Raw pt).getD i.val []).getD a.val []).getD b.val 0 =
      (((low3Z.getD i.val []).getD a.val []).getD b.val 0 - ((low3Z.getD 0 []).getD a.val []).getD b.val 0) +
      (((up3Z.getD i.val []).getD a.val []).getD b.val 0 - ((up3Z.getD 0 []).getD a.val []).getD b.val 0) := by
    change ((((List.range 5).map fun idx ↦
        let li := low3Z.getD idx []; let ui := up3Z.getD idx []
        (List.range 10).map fun a' ↦
          (List.range 10).map fun b' ↦
            (((li.getD a' []).getD b' 0 - ((low3Z.getD 0 []).getD a' []).getD b' 0) +
             ((ui.getD a' []).getD b' 0 - ((up3Z.getD 0 []).getD a' []).getD b' 0))).getD i.val []).getD a.val []).getD b.val 0 = _
    rw [getD_map_range _ 5 i.val [] i.isLt, getD_map_range _ 10 a.val [] a.isLt, getD_map_range _ 10 b.val 0 b.isLt]
  have hM_get' : (((computeForcing3M3 pt).getD i.val []).getD a.val []).getD b.val 0 =
      (((low3M.getD i.val []).getD a.val []).getD b.val 0 + (3 - ((low3M.getD 0 []).getD a.val []).getD b.val 0) +
       ((up3M.getD i.val []).getD a.val []).getD b.val 0 + (3 - ((up3M.getD 0 []).getD a.val []).getD b.val 0)) % 3 := hM_get
  change ((((computeForcing3M3 pt).getD i.val []).getD a.val []).getD b.val 0) < 3 ∧
      (((((computeForcing3M3 pt).getD i.val []).getD a.val []).getD b.val 0 : Nat) : ZMod 3) =
      ((((computeForcing3Raw pt).getD i.val []).getD a.val []).getD b.val 0 : ZMod 3)
  rw [hM_get', hZ_get]
  have hlow3M_lt : ∀ (k : Fin 5) (a' b' : Fin 10), (((low3M.getD k.val []).getD a'.val []).getD b'.val 0) < 3 := fun k a' b' ↦ by
    have hmlen : (lows3.zip low2M).length = 5 := by simp [lows3, low2M]
    have hlow2M_len : (low2M.getD k.val []).length = 10 := by
      dsimp only [low2M]; rw [getD_map _ lows3 k.val [] [] (by simp [lows3, k.isLt]), List.length_map, hbm3_len]
    have hzipM : (lows3.zip low2M).getD k.val ([], []) = (lows3.getD k.val [], low2M.getD k.val []) := by
      simp [List.getD_eq_getElem?_getD, lows3, low2M, k.isLt]
    dsimp only [low3M]
    rw [getD_map _ (lows3.zip low2M) k.val ([], []) [] (hmlen.symm ▸ k.isLt), hzipM,
        getD_map _ w10Grad15M3 a'.val [] [] (hg15m3_len.symm ▸ a'.isLt),
        getD_map _ (low2M.getD k.val []) b'.val 0 0 (hlow2M_len.symm ▸ b'.isLt)]
    exact Nat.mod_lt _ (by decide)
  have hup3M_lt : ∀ (k : Fin 5) (a' b' : Fin 10), (((up3M.getD k.val []).getD a'.val []).getD b'.val 0) < 3 := fun k a' b' ↦ by
    dsimp only [up3M]
    rw [getD_map_range _ 5 k.val [] k.isLt,
        getD_map _ w10Grad5M3 a'.val [] [] (hg5m3_len.symm ▸ a'.isLt),
        getD_map _ _ b'.val (0, 0, 0, 0, 0) 0 (by simp [b'.isLt])]
    exact Nat.mod_lt _ (by decide)
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  rw [coe_mod3]
  have hl0_lt : ((low3M.getD 0 []).getD a.val []).getD b.val 0 ≤ 3 := le_of_lt (hlow3M_lt 0 a b)
  have hu0_lt : ((up3M.getD 0 []).getD a.val []).getD b.val 0 ≤ 3 := le_of_lt (hup3M_lt 0 a b)
  have hl0_m : ((((low3M.getD 0 []).getD a.val []).getD b.val 0 : Nat) : ZMod 3) =
      ((((low3Z.getD 0 []).getD a.val []).getD b.val 0 : Int) : ZMod 3) := hlow3_mod3 0 a b
  have hu0_m : ((((up3M.getD 0 []).getD a.val []).getD b.val 0 : Nat) : ZMod 3) =
      ((((up3Z.getD 0 []).getD a.val []).getD b.val 0 : Int) : ZMod 3) := hup3_mod3 0 a b
  simp only [Nat.cast_add, coe_three_sub hl0_lt, coe_three_sub hu0_lt,
    hlow3_mod3 i a b, hl0_m, hup3_mod3 i a b, hu0_m]
  push_cast; ring

private theorem symForcing3EntryM3_eq (pt : List Int) (i : Fin 5) (a b : Fin 10) :
    symForcing3EntryM3 (computeForcing3M3 pt) (computeForcing3M3 (antiInitPtZ pt)) i.val a.val b.val =
      toMod3 (symForcing3EntryZ (computeForcing3Raw pt) (computeForcing3Raw (antiInitPtZ pt)) i.val a.val b.val) := by
  have h1ab := computeForcing3M3_spec pt i a b
  have h1ba := computeForcing3M3_spec pt i b a
  have h2ab := computeForcing3M3_spec (antiInitPtZ pt) i a b
  have h2ba := computeForcing3M3_spec (antiInitPtZ pt) i b a
  unfold symForcing3EntryM3 symForcing3EntryZ
  by_cases hab : a.val = b.val
  · simp only [beq_iff_eq.mpr hab, ↓reduceIte]
    refine eq_toMod3_of_zmod3 (Nat.mod_lt _ (by decide)) ?_
    have h1aa := computeForcing3M3_spec pt i a a
    have h2aa := computeForcing3M3_spec (antiInitPtZ pt) i a a
    rw [coe_mod3, Nat.cast_add, h1aa.2, h2aa.2, Int.cast_add]
  · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
    refine eq_toMod3_of_zmod3 (Nat.mod_lt _ (by decide)) ?_
    rw [coe_mod3]
    simp only [Nat.cast_add, h1ab.2, h1ba.2, h2ab.2, h2ba.2, Int.cast_add]
    ring

/-- **Soundness bridge:** fast mod-3 `Deg3Sym` chunk verification implies exact `checkDeg3SymChunk = true`! -/
theorem checkDeg3SymChunk_of_fast (colMasks : List Nat) (tables : List TriTree)
    (chunk : List (List Int × List (Nat × Nat × Nat)))
    (hfast : checkDeg3SymFastChunk colMasks tables chunk = true) :
    checkDeg3SymChunk colMasks tables chunk = true := by
  have h55_lt : ∀ p ∈ w10SymPairs55, p.1 < 10 ∧ p.2 < 10 := by
    have hall : w10SymPairs55.all (fun p ↦ decide (p.1 < 10 ∧ p.2 < 10)) = true := by decide +kernel
    exact fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp hall p hp)
  simp only [checkDeg3SymFastChunk, checkDeg3SymChunk, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hfast ⊢
  rintro ⟨pt, sfs⟩ hpt ⟨rowIdx, faceIdx, q⟩ hsf
  have h := hfast (pt, sfs) hpt (rowIdx, faceIdx, q) hsf
  rcases h with ⟨⟨⟨⟨hfi, hri⟩, hqlt⟩, hqmask⟩, hmul⟩
  have hf55_eq :
      (w10SymPairs55.map fun (a, b) ↦
        ((symForcing3EntryZ (computeForcing3Raw pt) (computeForcing3Raw (antiInitPtZ pt)) faceIdx a b).emod 3).toNat) =
      (w10SymPairs55.map fun (a, b) ↦
        symForcing3EntryM3 (computeForcing3M3 pt) (computeForcing3M3 (antiInitPtZ pt)) faceIdx a b) := by
    refine List.map_congr_left fun ⟨a, b⟩ hab ↦ ?_
    have hlt := h55_lt (a, b) hab
    exact (symForcing3EntryM3_eq pt ⟨faceIdx, hfi⟩ ⟨a, hlt.1⟩ ⟨b, hlt.2⟩).symm
  refine ⟨⟨⟨hri, hqlt⟩, hqmask⟩, ?_⟩
  simpa only [hf55_eq] using hmul

/-- Combine independently checked certificate points without evaluating the whole chunk. -/
theorem checkDeg3SymFastChunk_cons (cols : List Nat) (tables : List TriTree)
    (pt : List Int × List (Nat × Nat × Nat)) (rest : List (List Int × List (Nat × Nat × Nat)))
    (hpt : checkDeg3SymFastChunk cols tables [pt] = true)
    (hrest : checkDeg3SymFastChunk cols tables rest = true) :
    checkDeg3SymFastChunk cols tables (pt :: rest) = true := by
  unfold checkDeg3SymFastChunk at *
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] using And.intro hpt hrest

end IntegrableSystems.BHCC.GlobalO1DiagCorner.Deg3SymFast
