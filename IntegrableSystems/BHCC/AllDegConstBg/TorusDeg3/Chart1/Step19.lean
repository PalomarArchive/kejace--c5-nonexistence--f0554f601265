module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step19_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step19_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step19_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step19_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step19_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step19_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step19_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step19_sub0 : List BankStep := [
  .comb 7594 [(7571,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 1 1 1 2 1)]),(7489,[_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 2 2 2 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 3 1)])],
  .comb 7595 [(7493,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 1 1)]),(7489,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 2 2 1 3 5),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 2 2 2 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 2 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 1 1 2 1 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 3 2)])],
  .comb 7596 [(7575,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 1 1)]),(7489,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m3 0 2 1 3 3 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 2 1 2 2 3),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 2 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 1 1 2 1 3 1)])],
  .comb 7597 [(7576,[_p_Chart1_Step19_tN 0 _p_Chart1_Step19_m0]),(7489,[_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub0 = true := by decide +kernel

def _p_Chart1_Step19_sub1 : List BankStep := [
  .comb 7598 [(7577,[_p_Chart1_Step19_tN 0 _p_Chart1_Step19_m0]),(7489,[_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 1 2 3 3 1)])],
  .comb 7599 [(7578,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 1 1)]),(7489,[_p_Chart1_Step19_tN 3 (_p_Chart1_Step19_m4 0 3 1 5 2 1 3 4),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 3 1 4 2 2 3 4),_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m4 0 2 1 6 2 1 3 4),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 5 2 2 3 4),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m3 0 1 2 2 3 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 1 2 2 3 2)])],
  .comb 7600 [(7579,[_p_Chart1_Step19_tP 1 _p_Chart1_Step19_m0]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 1 1 3 2)])],
  .comb 7601 [(7507,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 2 1)]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub1 = true := by decide +kernel

def _p_Chart1_Step19_sub2 : List BankStep := [
  .comb 7602 [(7597,[_p_Chart1_Step19_tP 1 _p_Chart1_Step19_m0]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 1 1 1 2 1)])],
  .comb 7603 [(7596,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 1 3 1)]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 2 1 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 1 1 2 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 1 1 1 2 2)])],
  .comb 7604 [(7593,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 1 3 1)]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m2 1 1 2 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 2 2)])],
  .comb 7605 [(7552,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 2 3 1)]),(7504,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 1 1 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub2 = true := by decide +kernel

def _p_Chart1_Step19_sub3 : List BankStep := [
  .comb 7606 [(7584,[_p_Chart1_Step19_tP 1 _p_Chart1_Step19_m0]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 1 3 2 1)])],
  .comb 7607 [(7590,[_p_Chart1_Step19_tP 1 _p_Chart1_Step19_m0]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 2)])],
  .comb 7608 [(7591,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 1 3 1)]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 1 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 1 1 1 2 2 3 1)])],
  .comb 7609 [(7565,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 1 3 1)]),(7504,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 1 1 2 2 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub3 = true := by decide +kernel

def _p_Chart1_Step19_sub4 : List BankStep := [
  .comb 7610 [(7567,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 2 1)]),(7504,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 1 2)])],
  .comb 7611 [(7592,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 2 1)]),(7504,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 1 1 1)])],
  .comb 7612 [(7589,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 2 1)]),(7480,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 1 1 3 1)])],
  .comb 7613 [(7604,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 2)]),(7610,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 4 2 1 3 3),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 3 2 2 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 2 2 3 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m2 1 1 2 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub4 = true := by decide +kernel

def _p_Chart1_Step19_sub5 : List BankStep := [
  .divGuard 7614 7613 2,
  .comb 7615 [(7594,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 1 2)]),(7610,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 4 2 3),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 7 2 2 3 2),_p_Chart1_Step19_tN 4 (_p_Chart1_Step19_m4 0 2 1 6 2 3 3 2),_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m4 0 2 1 5 2 4 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 4 2 5 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 2 2 4 3 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 1 2 3 1),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 1 2 1 3 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 2 3 1)])],
  .comb 7616 [(7600,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 3)]),(7610,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 2 2 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 7 2 1 3 2),_p_Chart1_Step19_tP 5 (_p_Chart1_Step19_m3 1 6 2 2 3 2),_p_Chart1_Step19_tN 3 (_p_Chart1_Step19_m3 1 5 2 3 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 4 2 4 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 4 2 1 3 3),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 3 2 2 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 2 2 3 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 1 2 3 2)])],
  .comb 7617 [(7503,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 4)]),(7610,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub5 = true := by decide +kernel

def _p_Chart1_Step19_sub6 : List BankStep := [
  .comb 7618 [(7601,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 3)]),(7610,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 4),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 2 4)])],
  .divGuard 7619 7618 2,
  .comb 7620 [(7603,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 1 2)]),(7610,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 3 1 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 5 2 1 3 3),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 4 2 3 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 4 2 2 3 5),_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step19_tN 2 (_p_Chart1_Step19_m4 0 2 1 3 2 5 3 3),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 3 2 5 3 1),_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m4 0 2 1 3 2 4 3 2),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 3 2 3 3 5),_p_Chart1_Step19_tN 2 (_p_Chart1_Step19_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 2 2 6 3 3),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 2 2 6 3 1),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 2 2 5 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 2 2 4 3 5),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 2 2 4 3 3),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 2 1 2 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m4 0 2 1 1 2 5 3 3),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 2 1 1 2 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 2 2 3 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 1 2 2 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 3 2 2 3 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 2 2 3 3 2),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 1 2 4 3 2)])],
  .divGuard 7621 7620 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub6 = true := by decide +kernel

def _p_Chart1_Step19_sub7 : List BankStep := [
  .comb 7622 [(7602,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 1)]),(7610,[_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step19_tN 3 (_p_Chart1_Step19_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 2 1)])],
  .comb 7623 [(7598,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 1)]),(7610,[_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step19_tN 2 (_p_Chart1_Step19_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 0 1 2 5 3 1)])],
  .comb 7624 [(7580,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 1)]),(7610,[_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 2 2 1 3 1),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m2 1 2 3 2),_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m3 1 1 2 2 3 1),_p_Chart1_Step19_tN 3 (_p_Chart1_Step19_m3 1 1 2 1 3 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m2 2 3 3 1),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m2 2 2 3 2)])],
  .comb 7625 [(7599,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 1 2)]),(7610,[_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m4 0 3 1 7 2 1 3 4),_p_Chart1_Step19_tN 9 (_p_Chart1_Step19_m4 0 3 1 6 2 2 3 4),_p_Chart1_Step19_tP 8 (_p_Chart1_Step19_m4 0 3 1 5 2 3 3 4),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 3 1 4 2 4 3 4),_p_Chart1_Step19_tN 3 (_p_Chart1_Step19_m4 0 2 1 8 2 1 3 4),_p_Chart1_Step19_tP 10 (_p_Chart1_Step19_m4 0 2 1 7 2 2 3 4),_p_Chart1_Step19_tN 7 (_p_Chart1_Step19_m4 0 2 1 6 2 3 3 4),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m4 0 2 1 5 2 4 3 4),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step19_tP 4 (_p_Chart1_Step19_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 0 1 2 4 3 2),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m3 1 3 2 2 3 2),_p_Chart1_Step19_tN 3 (_p_Chart1_Step19_m3 1 2 2 3 3 2),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub7 = true := by decide +kernel

def _p_Chart1_Step19_sub8 : List BankStep := [
  .comb 7626 [(7582,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 1 2)]),(7610,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m3 1 2 2 1 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 1 2),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 1 2 2 3 1),_p_Chart1_Step19_tP 2 (_p_Chart1_Step19_m2 1 1 2 1),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 3 3 1),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m1 2 2)])],
  .comb 7627 [(7583,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m1 1 2)]),(7610,[_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m2 1 3 3 4),_p_Chart1_Step19_tP 3 (_p_Chart1_Step19_m3 1 2 2 1 3 4),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 1 2 3 5),_p_Chart1_Step19_tN 1 (_p_Chart1_Step19_m3 1 1 2 1 3 5),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 2 3 3 4),_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 2 2 3 5)])],
  .comb 7628 [(7605,[_p_Chart1_Step19_tP 1 (_p_Chart1_Step19_m2 0 1 1 4)]),(7610,[_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 2 1 3),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m2 0 1 1 4),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 0 1 2 2 3 2),_p_Chart1_Step19_tN 0 (_p_Chart1_Step19_m3 1 1 2 2 3 2)])],
  .divGuard 7629 7628 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step19_sub8 = true := by decide +kernel

def stepChunk19 : List BankStep := _p_Chart1_Step19_sub0 ++ _p_Chart1_Step19_sub1 ++ _p_Chart1_Step19_sub2 ++ _p_Chart1_Step19_sub3 ++ _p_Chart1_Step19_sub4 ++ _p_Chart1_Step19_sub5 ++ _p_Chart1_Step19_sub6 ++ _p_Chart1_Step19_sub7 ++ _p_Chart1_Step19_sub8

theorem step19_ok : checkStepChunk bank (deg3Guards 1) stepChunk19 = true := by
  unfold stepChunk19 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
