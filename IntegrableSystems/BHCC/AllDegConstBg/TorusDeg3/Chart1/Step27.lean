module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step27_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step27_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step27_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step27_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step27_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step27_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step27_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step27_sub0 : List BankStep := [
  .divGuard 7815 7814 1,
  .comb 7816 [(7713,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 1 3 1)]),(7776,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 2 3 1)]),(7777,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 1 3 1)]),(7791,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 1 2 1 3 1)])],
  .divGuard 7817 7816 0,
  .divGuard 7818 7817 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub0 = true := by decide +kernel

def _p_Chart1_Step27_sub1 : List BankStep := [
  .divGuard 7819 7818 2,
  .divGuard 7820 7819 3,
  .divGuard 7821 7820 4,
  .divGuard 7822 7821 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub1 = true := by decide +kernel

def _p_Chart1_Step27_sub2 : List BankStep := [
  .comb 7823 [(7714,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 4)])],
  .divGuard 7824 7823 4,
  .divGuard 7825 7824 5,
  .comb 7826 [(7715,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub2 = true := by decide +kernel

def _p_Chart1_Step27_sub3 : List BankStep := [
  .divGuard 7827 7826 4,
  .divGuard 7828 7827 5,
  .comb 7829 [(7716,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 2)])],
  .divGuard 7830 7829 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub3 = true := by decide +kernel

def _p_Chart1_Step27_sub4 : List BankStep := [
  .divGuard 7831 7830 5,
  .comb 7832 [(7717,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 3)])],
  .divGuard 7833 7832 4,
  .divGuard 7834 7833 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub4 = true := by decide +kernel

def _p_Chart1_Step27_sub5 : List BankStep := [
  .comb 7835 [(7719,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 6 1 3 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 6 1 2 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 5 1 6 2 8 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 5 1 5 2 7 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 5 1 4 2 6 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 5 1 3 2 7 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 5 1 3 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 5 1 2 2 6 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 4 1 8 2 4 3 2),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 4 1 7 2 5 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 4 1 7 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 6 2 7 3 5),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 4 1 6 2 6 3 2),_p_Chart1_Step27_tP 5 (_p_Chart1_Step27_m4 0 4 1 6 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 5 2 7 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 5 2 6 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 5 2 5 3 4),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 4 1 5 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 5 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 5 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 4 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 4 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 4 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 4 2 3 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 4 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 3 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 3 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 3 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 2 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 2 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 11 2 6 3 4),_p_Chart1_Step27_tP 5 (_p_Chart1_Step27_m4 0 3 1 10 2 7 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 10 2 5 3 4),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 3 1 9 2 8 3 4),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 3 1 9 2 6 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 9 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 8 2 9 3 4),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 3 1 8 2 7 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 8 2 6 3 7),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 8 2 6 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 8 2 5 3 6),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 3 1 8 2 5 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 8 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 8 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 7 2 7 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 7 2 5 3 7),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 5 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 4 3 6),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 3 1 7 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 8 3 5),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 3 1 6 2 7 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 6 2 6 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 8 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 7 3 5),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 3 1 5 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 5 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 5 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 5 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 3 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 7 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 6 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 7 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 6 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 6 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 10 2 6 3 6),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 10 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 9 2 7 3 6),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 9 2 5 3 6),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 2 1 9 2 4 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 9 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 8 2 6 3 6),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 8 2 6 3 2),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 2 1 8 2 5 3 3),_p_Chart1_Step27_tP 5 (_p_Chart1_Step27_m4 0 2 1 8 2 3 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 8 2 3 3 1),_p_Chart1_Step27_tP 5 (_p_Chart1_Step27_m4 0 2 1 7 2 7 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 6 3 7),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 6 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 7 2 5 3 2),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 2 1 7 2 4 3 3),_p_Chart1_Step27_tP 5 (_p_Chart1_Step27_m4 0 2 1 7 2 4 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 7 2 3 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 2 3 5),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 7 2 2 3 1),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 2 1 6 2 8 3 2),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 2 1 6 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 7),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 3),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 1),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 4),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 2 1 6 2 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 2 3 6),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 1 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 9 3 2),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 2 1 5 2 7 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 6 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 4),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 1),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 4),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 8 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 7 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 8 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 3 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 7 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 11 2 3 3 3),_p_Chart1_Step27_tP 5 (_p_Chart1_Step27_m4 0 1 1 10 2 4 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 10 2 2 3 3),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 1 1 9 2 5 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 9 2 3 3 5),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 1 1 9 2 3 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 9 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 8 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 8 2 4 3 5),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 1 1 8 2 4 3 3),_p_Chart1_Step27_tN 6 (_p_Chart1_Step27_m4 0 1 1 8 2 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 8 2 3 3 6),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 8 2 3 3 4),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 8 2 2 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 7 2 5 3 3),_p_Chart1_Step27_tP 9 (_p_Chart1_Step27_m4 0 1 1 7 2 5 3 1),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 7 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 7 2 3 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 7 2 2 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 7 2 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 7 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 7 2 1 3 5),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m4 0 1 1 6 2 6 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 6),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 5 2 7 3 1),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 5 2 4 3 4),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 5 2 2 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 1 1 4 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 6 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 10 2 3 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 9 2 4 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 1 9 2 2 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 8 2 3 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 7 2 3 3 6),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 6 2 2 3 6),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 6 2 1 3 1),_p_Chart1_Step27_tN 6 (_p_Chart1_Step27_m3 1 5 2 2 3 1),_p_Chart1_Step27_tP 9 (_p_Chart1_Step27_m3 1 4 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 4 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 3 2),_p_Chart1_Step27_tN 4 (_p_Chart1_Step27_m3 1 3 2 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 3 2 1 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 1 3 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 2 2 5 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 2 3 4),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m3 1 2 2 2 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m3 1 1 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub5 = true := by decide +kernel

def _p_Chart1_Step27_sub6 : List BankStep := [
  .divGuard 7836 7835 1,
  .divGuard 7837 7836 2,
  .divGuard 7838 7837 4,
  .divGuard 7839 7838 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub6 = true := by decide +kernel

def _p_Chart1_Step27_sub7 : List BankStep := [
  .comb 7840 [(7720,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 6 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 6 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 5 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 4 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 1 3 1)])],
  .divGuard 7841 7840 2,
  .divGuard 7842 7841 4,
  .divGuard 7843 7842 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub7 = true := by decide +kernel

def _p_Chart1_Step27_sub8 : List BankStep := [
  .comb 7844 [(7721,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 1 1 3 2)])],
  .divGuard 7845 7844 4,
  .divGuard 7846 7845 5,
  .comb 7847 [(7723,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 7 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 6 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 3 2 7 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 2 2 6 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 10 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 9 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 8 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 7 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 9 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 8 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 7 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 8 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 7 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 9 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 8 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 2 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 8 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 7 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 6 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 10 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 9 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 8 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 7 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 6 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 5 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 4 2 6 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 4 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 4 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 7 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 6 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 5 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 5 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 2 2 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 1 2 4 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 2 5 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub8 = true := by decide +kernel

def _p_Chart1_Step27_sub9 : List BankStep := [
  .divGuard 7848 7847 1,
  .divGuard 7849 7848 2,
  .divGuard 7850 7849 4,
  .divGuard 7851 7850 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub9 = true := by decide +kernel

def _p_Chart1_Step27_sub10 : List BankStep := [
  .comb 7852 [(7726,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 3 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 2 3 1)])],
  .divGuard 7853 7852 2,
  .divGuard 7854 7853 4,
  .divGuard 7855 7854 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub10 = true := by decide +kernel

def _p_Chart1_Step27_sub11 : List BankStep := [
  .comb 7856 [(7725,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 5 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 1 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m1 3 1)])],
  .divGuard 7857 7856 2,
  .divGuard 7858 7857 4,
  .divGuard 7859 7858 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub11 = true := by decide +kernel

def _p_Chart1_Step27_sub12 : List BankStep := [
  .comb 7860 [(7728,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 3 2 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 1 2 2 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 1 2 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 0 1 2 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 3 2 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m1 1 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 2 2 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m1 2 3)])],
  .divGuard 7861 7860 1,
  .divGuard 7862 7861 2,
  .divGuard 7863 7862 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub12 = true := by decide +kernel

def _p_Chart1_Step27_sub13 : List BankStep := [
  .divGuard 7864 7863 5,
  .comb 7865 [(7730,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 5 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 0 2 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 0 1 1 3 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 0 1 1 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 6 2 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 5 2 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 5 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 2 3 2)])],
  .divGuard 7866 7865 2,
  .divGuard 7867 7866 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub13 = true := by decide +kernel

def _p_Chart1_Step27_sub14 : List BankStep := [
  .divGuard 7868 7867 4,
  .divGuard 7869 7868 5,
  .comb 7870 [(7732,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 6),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 5),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 4)])],
  .divGuard 7871 7870 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub14 = true := by decide +kernel

def _p_Chart1_Step27_sub15 : List BankStep := [
  .divGuard 7872 7871 5,
  .comb 7873 [(7734,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 1 3 2 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 2 2 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 4 2 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 0 1 1 2 2 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 0 1 2 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 2 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 3 2 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 2 2 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 1 2 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m1 1 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m1 2 1)])],
  .divGuard 7874 7873 1,
  .divGuard 7875 7874 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub15 = true := by decide +kernel

def _p_Chart1_Step27_sub16 : List BankStep := [
  .divGuard 7876 7875 4,
  .divGuard 7877 7876 5,
  .comb 7878 [(7735,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 4 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 2 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 2 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 1 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 1 3 2)])],
  .divGuard 7879 7878 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub16 = true := by decide +kernel

def _p_Chart1_Step27_sub17 : List BankStep := [
  .divGuard 7880 7879 4,
  .divGuard 7881 7880 5,
  .comb 7882 [(7736,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 2 2 2 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 1 2 1 3 1)])],
  .divGuard 7883 7882 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub17 = true := by decide +kernel

def _p_Chart1_Step27_sub18 : List BankStep := [
  .divGuard 7884 7883 4,
  .divGuard 7885 7884 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub18 = true := by decide +kernel

def _p_Chart1_Step27_sub19 : List BankStep := [
  .comb 7886 [(7739,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 5 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 5 2 3 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 4 1 4 2 5 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 4 1 4 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 4 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 4 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 3 2 6 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 3 2 5 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 4 1 3 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 8 2 6 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 8 2 5 3 5),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 7 2 7 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 7 2 6 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 7 2 5 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 8 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 7 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 6 2 6 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 6 2 5 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 7 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 6 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 7 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 7 2 6 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 5 3 7),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 7 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 7),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 6 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 6 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 5),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 5),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 1),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 5 2 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 4 2 7 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 6 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 8 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 7 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 3 2 6 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 7 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 8 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 8 2 2 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 7 2 4 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 7 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 7 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 7 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 6 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 2 3 6),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 6 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 5 2 4 3 3),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 1 1 5 2 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 5 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 5 2 2 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 5 2 1 3 6),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 4 2 5 3 1),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 1 1 4 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 6 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 7 2 3 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 7 2 2 3 6),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 6 2 2 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 6 2 1 3 6),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 3 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m3 1 2 2 2 3 1),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m3 1 2 2 1 3 2),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m3 1 1 2 3 3 1),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m3 1 1 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 2 4 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 2 3 3 2)])],
  .divGuard 7887 7886 1,
  .divGuard 7888 7887 2,
  .divGuard 7889 7888 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub19 = true := by decide +kernel

def _p_Chart1_Step27_sub20 : List BankStep := [
  .divGuard 7890 7889 5,
  .comb 7891 [(7741,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 5 2 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 0 1 1 4 2 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 3 2 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m1 1 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m2 1 1 2 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m1 2 2)])],
  .divGuard 7892 7891 1,
  .divGuard 7893 7892 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub20 = true := by decide +kernel

def _p_Chart1_Step27_sub21 : List BankStep := [
  .divGuard 7894 7893 4,
  .divGuard 7895 7894 5,
  .comb 7896 [(7742,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 5 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 1 2 4 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 2 2 6 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 2 2 6 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 1 2 5 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 1 2 1 3 3)])],
  .divGuard 7897 7896 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub21 = true := by decide +kernel

def _p_Chart1_Step27_sub22 : List BankStep := [
  .divGuard 7898 7897 4,
  .divGuard 7899 7898 5,
  .comb 7900 [(7743,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 5 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 0 2 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 6 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 5 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 5 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 2 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 2 3 1)])],
  .divGuard 7901 7900 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub22 = true := by decide +kernel

def _p_Chart1_Step27_sub23 : List BankStep := [
  .divGuard 7902 7901 2,
  .divGuard 7903 7902 2,
  .divGuard 7904 7903 4,
  .divGuard 7905 7904 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub23 = true := by decide +kernel

def _p_Chart1_Step27_sub24 : List BankStep := [
  .comb 7906 [(7744,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 1 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 0 3 1 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 2 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 0 2 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 0 1 1 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 5 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 2 3 1)])],
  .divGuard 7907 7906 0,
  .divGuard 7908 7907 2,
  .divGuard 7909 7908 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub24 = true := by decide +kernel

def _p_Chart1_Step27_sub25 : List BankStep := [
  .divGuard 7910 7909 4,
  .divGuard 7911 7910 5,
  .comb 7912 [(7745,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 6 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 1 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 6 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 3 2 2 3 3)])],
  .divGuard 7913 7912 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub25 = true := by decide +kernel

def _p_Chart1_Step27_sub26 : List BankStep := [
  .divGuard 7914 7913 4,
  .divGuard 7915 7914 5,
  .comb 7916 [(7746,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 1 1 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 4 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 1 3 2)])],
  .divGuard 7917 7916 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub26 = true := by decide +kernel

def _p_Chart1_Step27_sub27 : List BankStep := [
  .divGuard 7918 7917 5,
  .comb 7919 [(7747,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 1 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 1 3 1)])],
  .divGuard 7920 7919 2,
  .divGuard 7921 7920 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub27 = true := by decide +kernel

def _p_Chart1_Step27_sub28 : List BankStep := [
  .divGuard 7922 7921 5,
  .comb 7923 [(7748,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 1 3 2)])],
  .divGuard 7924 7923 2,
  .divGuard 7925 7924 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub28 = true := by decide +kernel

def _p_Chart1_Step27_sub29 : List BankStep := [
  .divGuard 7926 7925 5,
  .comb 7927 [(7749,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 1 3 2)])],
  .divGuard 7928 7927 4,
  .divGuard 7929 7928 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub29 = true := by decide +kernel

def _p_Chart1_Step27_sub30 : List BankStep := [
  .comb 7930 [(7750,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 4 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 3 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 1 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 2 3 4)])],
  .divGuard 7931 7930 2,
  .divGuard 7932 7931 4,
  .divGuard 7933 7932 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub30 = true := by decide +kernel

def _p_Chart1_Step27_sub31 : List BankStep := [
  .comb 7934 [(7751,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 0 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 5 2 1 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 3 4)])],
  .divGuard 7935 7934 2,
  .divGuard 7936 7935 4,
  .divGuard 7937 7936 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub31 = true := by decide +kernel

def _p_Chart1_Step27_sub32 : List BankStep := [
  .comb 7938 [(7724,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 3 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 2 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 3 1 1 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 0 2 1 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 2 3 1)])],
  .divGuard 7939 7938 2,
  .divGuard 7940 7939 4,
  .divGuard 7941 7940 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub32 = true := by decide +kernel

def _p_Chart1_Step27_sub33 : List BankStep := [
  .comb 7942 [(7729,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 0 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 1 3 1)])],
  .divGuard 7943 7942 2,
  .divGuard 7944 7943 4,
  .divGuard 7945 7944 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub33 = true := by decide +kernel

def _p_Chart1_Step27_sub34 : List BankStep := [
  .comb 7946 [(7754,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 5 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 4 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 1 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 7 2 5 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 2 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 4 2 6 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 0 2 1 3 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 2 2 6 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 1 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 2 1 1 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 5 2 1 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 0 1 1 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 0 1 1 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 7 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 6 2 1 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 6 2 1 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 1 5 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 5 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 4 2 3 3 2),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m3 1 4 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 3 2 2 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 2 2 1 3 2)])],
  .divGuard 7947 7946 2,
  .divGuard 7948 7947 2,
  .divGuard 7949 7948 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub34 = true := by decide +kernel

def _p_Chart1_Step27_sub35 : List BankStep := [
  .divGuard 7950 7949 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub35 = true := by decide +kernel

def _p_Chart1_Step27_sub36 : List BankStep := [
  .comb 7951 [(7758,[_p_Chart1_Step27_tP 1 _p_Chart1_Step27_m0]),(7822,[_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 5 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 5 2 4 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 4 1 4 2 6 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 4 1 4 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 4 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 4 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 3 2 7 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 3 2 6 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 4 1 3 2 5 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 4 1 2 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 4 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 8 2 7 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 8 2 6 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 7 2 8 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 7 2 7 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 7 2 6 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 7 2 5 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 9 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 8 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 3 1 6 2 7 3 5),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 3 1 6 2 6 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 6 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 6 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 8 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 7 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 6 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 5 2 4 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 5 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 7 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 6 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 4 2 5 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 4 2 4 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 8 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 7 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 3 2 6 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 3 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 3 1 2 2 7 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 3 1 2 2 6 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 8 2 6 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 8 2 5 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 7 2 7 3 5),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 7 2 6 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 7 2 5 3 5),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 7 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 8 3 5),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 7 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 6 2 6 3 5),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 2 1 6 2 4 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 3 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 6 2 3 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 6 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 7 3 5),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 2 1 5 2 5 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 4 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 6 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 6 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 8 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 8 2 3 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 7 2 5 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 7 2 4 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 7 2 3 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 7 2 2 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 6 2 6 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 5 3 3),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m4 0 1 1 6 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 4 3 2),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 6 2 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 6 2 2 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 6 2 1 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 5 2 5 3 4),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 1 1 5 2 5 3 2),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 5 2 4 3 3),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 5 2 4 3 1),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m4 0 1 1 4 2 6 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m4 0 1 1 4 2 5 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 4 2 4 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 3 2 7 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 6 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 0 1 1 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 8 2 3 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 8 2 2 3 3),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 7 2 4 3 4),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 1 7 2 3 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 7 2 2 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 7 2 1 3 3),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 6 2 5 3 4),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 6 2 4 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 1 6 2 3 3 4),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 6 2 2 3 3),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 6 2 1 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 1 6 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 5 2 4 3 4),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 5 2 3 3 3),_p_Chart1_Step27_tN 1 (_p_Chart1_Step27_m3 1 5 2 2 3 2),_p_Chart1_Step27_tP 2 (_p_Chart1_Step27_m3 1 5 2 1 3 1),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m3 1 4 2 3 3 2),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 2 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m3 1 4 2 1 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 1 4 3 1),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m3 1 3 2 2 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m3 1 3 2 1 3 1),_p_Chart1_Step27_tN 3 (_p_Chart1_Step27_m3 1 2 2 3 3 2),_p_Chart1_Step27_tP 4 (_p_Chart1_Step27_m3 1 2 2 2 3 1),_p_Chart1_Step27_tP 3 (_p_Chart1_Step27_m3 1 1 2 4 3 2),_p_Chart1_Step27_tN 2 (_p_Chart1_Step27_m3 1 1 2 3 3 1),_p_Chart1_Step27_tN 0 (_p_Chart1_Step27_m2 2 5 3 2),_p_Chart1_Step27_tP 1 (_p_Chart1_Step27_m2 2 4 3 1)])],
  .divGuard 7952 7951 1,
  .divGuard 7953 7952 2,
  .divGuard 7954 7953 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub36 = true := by decide +kernel

def _p_Chart1_Step27_sub37 : List BankStep := [
  .divGuard 7955 7954 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step27_sub37 = true := by decide +kernel

def stepChunk27 : List BankStep := _p_Chart1_Step27_sub0 ++ _p_Chart1_Step27_sub1 ++ _p_Chart1_Step27_sub2 ++ _p_Chart1_Step27_sub3 ++ _p_Chart1_Step27_sub4 ++ _p_Chart1_Step27_sub5 ++ _p_Chart1_Step27_sub6 ++ _p_Chart1_Step27_sub7 ++ _p_Chart1_Step27_sub8 ++ _p_Chart1_Step27_sub9 ++ _p_Chart1_Step27_sub10 ++ _p_Chart1_Step27_sub11 ++ _p_Chart1_Step27_sub12 ++ _p_Chart1_Step27_sub13 ++ _p_Chart1_Step27_sub14 ++ _p_Chart1_Step27_sub15 ++ _p_Chart1_Step27_sub16 ++ _p_Chart1_Step27_sub17 ++ _p_Chart1_Step27_sub18 ++ _p_Chart1_Step27_sub19 ++ _p_Chart1_Step27_sub20 ++ _p_Chart1_Step27_sub21 ++ _p_Chart1_Step27_sub22 ++ _p_Chart1_Step27_sub23 ++ _p_Chart1_Step27_sub24 ++ _p_Chart1_Step27_sub25 ++ _p_Chart1_Step27_sub26 ++ _p_Chart1_Step27_sub27 ++ _p_Chart1_Step27_sub28 ++ _p_Chart1_Step27_sub29 ++ _p_Chart1_Step27_sub30 ++ _p_Chart1_Step27_sub31 ++ _p_Chart1_Step27_sub32 ++ _p_Chart1_Step27_sub33 ++ _p_Chart1_Step27_sub34 ++ _p_Chart1_Step27_sub35 ++ _p_Chart1_Step27_sub36 ++ _p_Chart1_Step27_sub37

theorem step27_ok : checkStepChunk bank (deg3Guards 1) stepChunk27 = true := by
  unfold stepChunk27 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
