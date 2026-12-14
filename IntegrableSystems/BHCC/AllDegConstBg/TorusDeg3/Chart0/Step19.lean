module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step19_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step19_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step19_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step19_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step19_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step19_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step19_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step19_sub0 : List BankStep := [
  .comb 6879 [(6833,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 3 2 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 3 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m2 0 4 2 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m3 0 2 1 4 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 1 3 3 2),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 3)])],
  .comb 6880 [(6863,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 0 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 2 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m2 2 1 3 2)])],
  .comb 6881 [(6835,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 4 2 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m3 0 2 1 2 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 1 1 3 2)])],
  .comb 6882 [(6836,[_p_Chart0_Step19_tN 0 _p_Chart0_Step19_m0]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 3 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 2 2 3 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 4 2 1 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 3 2 2 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 3 2 1 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step19_sub0 = true := by decide +kernel

def _p_Chart0_Step19_sub1 : List BankStep := [
  .comb 6883 [(6865,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 0 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 1 2 2 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 2 3)])],
  .comb 6884 [(6857,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 4 2 3 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 4 2 1 3 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 1 3 3)])],
  .comb 6885 [(6866,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 3 2 3 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 2 2 4 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 2 2 3 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 3 1 1 2 1),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 4 2 2 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 3 2 3 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 3 2 2 3 4),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 4 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 2 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 1 1 1 2 1 3 2)])],
  .comb 6886 [(6859,[_p_Chart0_Step19_tN 0 _p_Chart0_Step19_m0]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 4 2 4 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 4 2 3 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 2 2 6 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 2 2 5 3 4),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m3 0 3 1 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 3 1 1 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 5 2 3 3 3),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 5 2 2 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 4 2 4 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 4 2 2 3 5),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 3 2 5 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 3 2 4 3 4),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m3 0 2 1 3 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 6 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 4 3 5),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 2 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step19_sub1 = true := by decide +kernel

def _p_Chart0_Step19_sub2 : List BankStep := [
  .comb 6887 [(6860,[_p_Chart0_Step19_tN 0 _p_Chart0_Step19_m0]),(6800,[_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 3 1 2 2 2 3 1),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 3 1 1 2 1 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 4)])],
  .comb 6888 [(6858,[_p_Chart0_Step19_tN 0 _p_Chart0_Step19_m0]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 3 2 3 3 3),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 4 1 2 2 4 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 2 2 3 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 5 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 4 3 4),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 4 2 2 3 3),_p_Chart0_Step19_tN 2 (_p_Chart0_Step19_m4 0 2 1 3 2 3 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 3 2 2 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 5),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 5 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 1 2 4 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 5)])],
  .comb 6889 [(6837,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 1 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m2 0 2 3 1)])],
  .comb 6890 [(6838,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m3 0 2 1 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 2 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step19_sub2 = true := by decide +kernel

def _p_Chart0_Step19_sub3 : List BankStep := [
  .comb 6891 [(6862,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 2 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 5 1 2 2 2 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 5 1 1 2 3 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 3 2 4 3 3),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 4 1 2 2 5 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 2 2 4 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 6 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 5 3 4),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 3 1 3 2 1 3 3),_p_Chart0_Step19_tP 3 (_p_Chart0_Step19_m4 0 3 1 2 2 2 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 3 1 2 2 1 3 4),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 3 1 1 2 3 3 3),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 3 1 1 2 2 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 3 2 1),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 4 2 3 3 3),_p_Chart0_Step19_tN 2 (_p_Chart0_Step19_m4 0 2 1 3 2 4 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 3 2 3 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 4 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 5),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 6 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 1 2 5 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 4 3 5),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 1 1 2 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 1 2 1 3 2)])],
  .comb 6892 [(6842,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 3),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m2 0 2 1 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m2 0 2 3 1)])],
  .comb 6893 [(6843,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 2 3 3),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 4),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m3 0 2 1 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m2 0 2 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m1 0 2)])],
  .comb 6894 [(6867,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 3 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step19_sub3 = true := by decide +kernel

def _p_Chart0_Step19_sub4 : List BankStep := [
  .comb 6895 [(6868,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 2 2 3 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 4 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 4 1 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 4 2 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 3 2 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 3 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 4),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 4 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 4),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 1 1 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 1 2 1 3 2)])],
  .comb 6896 [(6840,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 2 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 2 3 4),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 1 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 4),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 1 3 5),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 2 1)])],
  .comb 6897 [(6841,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 2 2 3 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 4 3 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m1 0 2)])],
  .comb 6898 [(6832,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step19_sub4 = true := by decide +kernel

def _p_Chart0_Step19_sub5 : List BankStep := [
  .comb 6899 [(6869,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 4 2 1 3 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 2 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m3 0 2 2 1 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 2 3 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 2 2 3 2)])],
  .comb 6900 [(6834,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m1 1 1)]),(6800,[_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 4 1 1 2 1 3 2),_p_Chart0_Step19_tN 1 (_p_Chart0_Step19_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step19_tP 2 (_p_Chart0_Step19_m3 0 2 1 2 3 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m2 0 2 1 2),_p_Chart0_Step19_tP 1 (_p_Chart0_Step19_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m3 0 2 1 1 3 3),_p_Chart0_Step19_tN 0 (_p_Chart0_Step19_m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step19_sub5 = true := by decide +kernel

def stepChunk19 : List BankStep := _p_Chart0_Step19_sub0 ++ _p_Chart0_Step19_sub1 ++ _p_Chart0_Step19_sub2 ++ _p_Chart0_Step19_sub3 ++ _p_Chart0_Step19_sub4 ++ _p_Chart0_Step19_sub5

theorem step19_ok : checkStepChunk bank (deg3Guards 0) stepChunk19 = true := by
  unfold stepChunk19 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
