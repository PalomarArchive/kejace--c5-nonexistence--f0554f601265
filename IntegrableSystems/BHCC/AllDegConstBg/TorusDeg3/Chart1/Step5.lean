module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step5_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step5_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step5_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step5_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step5_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step5_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step5_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step5_sub0 : List BankStep := [
  .comb 2643 [(2154,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 3 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 1 3 1)])],
  .comb 2644 [(2155,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 1 1 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2645 [(1441,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 2 3 3)])],
  .comb 2646 [(2433,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 3 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub0 = true := by decide +kernel

def _p_Chart1_Step5_sub1 : List BankStep := [
  .comb 2647 [(1454,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1)])],
  .comb 2648 [(1455,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1)])],
  .comb 2649 [(2434,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2650 [(1459,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub1 = true := by decide +kernel

def _p_Chart1_Step5_sub2 : List BankStep := [
  .comb 2651 [(1460,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2652 [(2438,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2653 [(1769,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 2)])],
  .comb 2654 [(2439,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub2 = true := by decide +kernel

def _p_Chart1_Step5_sub3 : List BankStep := [
  .comb 2655 [(1639,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2656 [(1640,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 4 1 1 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 3 1 2 2 1 3 2)])],
  .comb 2657 [(1579,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1)])],
  .comb 2658 [(1581,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub3 = true := by decide +kernel

def _p_Chart1_Step5_sub4 : List BankStep := [
  .comb 2659 [(1478,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 3)])],
  .comb 2660 [(2443,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2661 [(2444,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2662 [(2446,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub4 = true := by decide +kernel

def _p_Chart1_Step5_sub5 : List BankStep := [
  .comb 2663 [(2210,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2664 [(2211,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 2)])],
  .comb 2665 [(2449,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2666 [(2000,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub5 = true := by decide +kernel

def _p_Chart1_Step5_sub6 : List BankStep := [
  .comb 2667 [(2450,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 1 3 2)])],
  .comb 2668 [(1715,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 3 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 2 2 2 3 3)])],
  .comb 2669 [(1716,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 2 2 3 2)])],
  .comb 2670 [(1717,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 3 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub6 = true := by decide +kernel

def _p_Chart1_Step5_sub7 : List BankStep := [
  .comb 2671 [(2455,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 3 1 2 2 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 2 1 3 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1)])],
  .comb 2672 [(2456,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 3 1 2 2 1 3 1)])],
  .comb 2673 [(2457,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2674 [(1516,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub7 = true := by decide +kernel

def _p_Chart1_Step5_sub8 : List BankStep := [
  .comb 2675 [(2459,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2676 [(1519,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 4)])],
  .comb 2677 [(1787,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 4)])],
  .comb 2678 [(2462,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub8 = true := by decide +kernel

def _p_Chart1_Step5_sub9 : List BankStep := [
  .comb 2679 [(1525,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 4 3 2)])],
  .comb 2680 [(1594,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 4 3 1)])],
  .comb 2681 [(1531,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 3)])],
  .comb 2682 [(2466,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub9 = true := by decide +kernel

def _p_Chart1_Step5_sub10 : List BankStep := [
  .comb 2683 [(1658,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 1 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 1 2 2 3 3)])],
  .comb 2684 [(2467,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 4 1 2 2 2 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2685 [(1660,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 4 1 1 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 1 2 2 1)])],
  .comb 2686 [(1791,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub10 = true := by decide +kernel

def _p_Chart1_Step5_sub11 : List BankStep := [
  .comb 2687 [(2219,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 2 3 1)])],
  .comb 2688 [(2008,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0]),(674,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 1 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m2 0 3 3 3)])],
  .comb 2689 [(680,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0])],
  .comb 2690 [(702,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub11 = true := by decide +kernel

def _p_Chart1_Step5_sub12 : List BankStep := [
  .comb 2691 [(704,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 2 1)])],
  .comb 2692 [(715,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 1 2 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 1 2 1 3 1)])],
  .comb 2693 [(721,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m2 1 2 3 1)])],
  .comb 2694 [(747,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub12 = true := by decide +kernel

def _p_Chart1_Step5_sub13 : List BankStep := [
  .comb 2695 [(750,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2696 [(1750,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 1 2 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 1)])],
  .comb 2697 [(795,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 2 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 2 3 1)])],
  .comb 2698 [(810,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub13 = true := by decide +kernel

def _p_Chart1_Step5_sub14 : List BankStep := [
  .comb 2699 [(2048,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 1 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 1)])],
  .comb 2700 [(1572,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 3 2 1)])],
  .comb 2701 [(2147,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 1 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m1 1 3)])],
  .comb 2702 [(1771,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub14 = true := by decide +kernel

def _p_Chart1_Step5_sub15 : List BankStep := [
  .comb 2703 [(1578,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2704 [(1854,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 2)])],
  .comb 2705 [(1955,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 2 3 2)])],
  .comb 2706 [(2322,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub15 = true := by decide +kernel

def _p_Chart1_Step5_sub16 : List BankStep := [
  .comb 2707 [(2497,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 1)])],
  .comb 2708 [(2168,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2709 [(2499,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 1 3 1)])],
  .comb 2710 [(2106,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub16 = true := by decide +kernel

def _p_Chart1_Step5_sub17 : List BankStep := [
  .comb 2711 [(1958,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 2 1)])],
  .comb 2712 [(2170,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 1 1)])],
  .comb 2713 [(2501,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 1)])],
  .comb 2714 [(2171,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub17 = true := by decide +kernel

def _p_Chart1_Step5_sub18 : List BankStep := [
  .comb 2715 [(2507,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 1)])],
  .comb 2716 [(2508,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 1)])],
  .comb 2717 [(2509,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2718 [(2510,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub18 = true := by decide +kernel

def _p_Chart1_Step5_sub19 : List BankStep := [
  .comb 2719 [(2175,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 1)])],
  .comb 2720 [(2176,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 3 3 1)])],
  .comb 2721 [(2178,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 1 1 2)])],
  .comb 2722 [(2179,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub19 = true := by decide +kernel

def _p_Chart1_Step5_sub20 : List BankStep := [
  .comb 2723 [(2265,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2724 [(2023,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2725 [(2328,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2726 [(2516,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub20 = true := by decide +kernel

def _p_Chart1_Step5_sub21 : List BankStep := [
  .comb 2727 [(2331,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 1)])],
  .comb 2728 [(2520,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2729 [(2266,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 1 3 2)])],
  .comb 2730 [(2026,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub21 = true := by decide +kernel

def _p_Chart1_Step5_sub22 : List BankStep := [
  .comb 2731 [(2334,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2732 [(2522,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 1 3 1)])],
  .comb 2733 [(2268,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])],
  .comb 2734 [(2269,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub22 = true := by decide +kernel

def _p_Chart1_Step5_sub23 : List BankStep := [
  .comb 2735 [(2270,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2736 [(2272,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 1 3 1)])],
  .comb 2737 [(2273,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 3 1)])],
  .comb 2738 [(2336,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub23 = true := by decide +kernel

def _p_Chart1_Step5_sub24 : List BankStep := [
  .comb 2739 [(2526,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 1)])],
  .comb 2740 [(2029,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 1 3 1)])],
  .comb 2741 [(2338,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 3 1)])],
  .comb 2742 [(2528,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub24 = true := by decide +kernel

def _p_Chart1_Step5_sub25 : List BankStep := [
  .comb 2743 [(2033,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 2)])],
  .comb 2744 [(2188,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 1 2 2)])],
  .comb 2745 [(2129,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 1)])],
  .comb 2746 [(1979,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub25 = true := by decide +kernel

def _p_Chart1_Step5_sub26 : List BankStep := [
  .comb 2747 [(2349,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 2)])],
  .comb 2748 [(2350,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 1 3 1)])],
  .comb 2749 [(1947,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2750 [(2046,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub26 = true := by decide +kernel

def _p_Chart1_Step5_sub27 : List BankStep := [
  .comb 2751 [(1982,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 3 1)])],
  .comb 2752 [(2141,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 2 2 1)])],
  .comb 2753 [(2542,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 1)])],
  .comb 2754 [(2544,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub27 = true := by decide +kernel

def _p_Chart1_Step5_sub28 : List BankStep := [
  .comb 2755 [(2545,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2756 [(2149,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 3 3 1)])],
  .comb 2757 [(2150,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 1)])],
  .comb 2758 [(2151,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub28 = true := by decide +kernel

def _p_Chart1_Step5_sub29 : List BankStep := [
  .comb 2759 [(1995,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 3 3 1)])],
  .comb 2760 [(1996,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2761 [(2158,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 1)])],
  .comb 2762 [(2159,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub29 = true := by decide +kernel

def _p_Chart1_Step5_sub30 : List BankStep := [
  .comb 2763 [(2549,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2764 [(2550,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2765 [(2551,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])],
  .comb 2766 [(2552,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub30 = true := by decide +kernel

def _p_Chart1_Step5_sub31 : List BankStep := [
  .comb 2767 [(2352,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 1)])],
  .comb 2768 [(2003,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 3 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 2 2 1 3 1)])],
  .comb 2769 [(2004,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2770 [(2169,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub31 = true := by decide +kernel

def _p_Chart1_Step5_sub32 : List BankStep := [
  .comb 2771 [(2556,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])],
  .comb 2772 [(2557,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 2)])],
  .comb 2773 [(2358,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 3 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2774 [(2563,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub32 = true := by decide +kernel

def _p_Chart1_Step5_sub33 : List BankStep := [
  .comb 2775 [(1136,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 3)])],
  .comb 2776 [(2365,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2777 [(2261,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 3 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 3 3 2)])],
  .comb 2778 [(1163,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 3 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub33 = true := by decide +kernel

def _p_Chart1_Step5_sub34 : List BankStep := [
  .comb 2779 [(2568,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 3 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2780 [(2018,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 1)])],
  .comb 2781 [(1604,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 3 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 2 3)])],
  .comb 2782 [(2223,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub34 = true := by decide +kernel

def _p_Chart1_Step5_sub35 : List BankStep := [
  .comb 2783 [(2572,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2784 [(2117,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 3 2 1)])],
  .comb 2785 [(2573,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 1)])],
  .comb 2786 [(2575,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub35 = true := by decide +kernel

def _p_Chart1_Step5_sub36 : List BankStep := [
  .comb 2787 [(2225,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1)])],
  .comb 2788 [(2576,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 2 3 1)])],
  .comb 2789 [(2181,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 2 2 2)])],
  .comb 2790 [(1963,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub36 = true := by decide +kernel

def _p_Chart1_Step5_sub37 : List BankStep := [
  .comb 2791 [(2377,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2792 [(2581,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2793 [(2584,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2794 [(1738,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub37 = true := by decide +kernel

def _p_Chart1_Step5_sub38 : List BankStep := [
  .comb 2795 [(1739,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 2)])],
  .comb 2796 [(1740,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2797 [(2267,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 1 3 3)])],
  .comb 2798 [(2027,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub38 = true := by decide +kernel

def _p_Chart1_Step5_sub39 : List BankStep := [
  .comb 2799 [(2380,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 3 2 1)])],
  .comb 2800 [(2271,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 1 3 3)])],
  .comb 2801 [(2028,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 2 3 3 2)])],
  .comb 2802 [(2384,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub39 = true := by decide +kernel

def _p_Chart1_Step5_sub40 : List BankStep := [
  .comb 2803 [(2274,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 1 3 3)])],
  .comb 2804 [(2275,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m1 3 3)])],
  .comb 2805 [(2276,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])],
  .comb 2806 [(2277,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub40 = true := by decide +kernel

def _p_Chart1_Step5_sub41 : List BankStep := [
  .comb 2807 [(2278,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 1 3 2)])],
  .comb 2808 [(2030,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 2)])],
  .comb 2809 [(2592,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 1 1)])],
  .comb 2810 [(2034,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub41 = true := by decide +kernel

def _p_Chart1_Step5_sub42 : List BankStep := [
  .comb 2811 [(2035,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 3 3 1)])],
  .comb 2812 [(2128,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 1)])],
  .comb 2813 [(1939,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2814 [(2132,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 3 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 4 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub42 = true := by decide +kernel

def _p_Chart1_Step5_sub43 : List BankStep := [
  .comb 2815 [(1812,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 1 1 2 3 3)])],
  .comb 2816 [(1975,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 3 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 2)])],
  .comb 2817 [(1745,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2818 [(2599,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub43 = true := by decide +kernel

def _p_Chart1_Step5_sub44 : List BankStep := [
  .comb 2819 [(1294,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 1)])],
  .comb 2820 [(2391,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 2821 [(1298,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 1)])],
  .comb 2822 [(2602,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub44 = true := by decide +kernel

def _p_Chart1_Step5_sub45 : List BankStep := [
  .comb 2823 [(2393,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 3 3 2)])],
  .comb 2824 [(2604,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 2)])],
  .comb 2825 [(1306,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2826 [(1686,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub45 = true := by decide +kernel

def _p_Chart1_Step5_sub46 : List BankStep := [
  .comb 2827 [(2606,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2828 [(2397,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 2)])],
  .comb 2829 [(2609,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 2)])],
  .comb 2830 [(1317,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub46 = true := by decide +kernel

def _p_Chart1_Step5_sub47 : List BankStep := [
  .comb 2831 [(1560,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 3 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 4 2 1)])],
  .comb 2832 [(2242,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 2 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 3 2 1)])],
  .comb 2833 [(2243,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 3 2 1)])],
  .comb 2834 [(1334,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub47 = true := by decide +kernel

def _p_Chart1_Step5_sub48 : List BankStep := [
  .comb 2835 [(2407,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 2)])],
  .comb 2836 [(1342,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 2 3 1)])],
  .comb 2837 [(2617,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2)])],
  .comb 2838 [(2416,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub48 = true := by decide +kernel

def _p_Chart1_Step5_sub49 : List BankStep := [
  .comb 2839 [(2623,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2840 [(1371,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2841 [(2626,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2842 [(1566,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub49 = true := by decide +kernel

def _p_Chart1_Step5_sub50 : List BankStep := [
  .comb 2843 [(2246,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 1)])],
  .comb 2844 [(2627,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2845 [(1383,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 1)])],
  .comb 2846 [(1570,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 3 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 4 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub50 = true := by decide +kernel

def _p_Chart1_Step5_sub51 : List BankStep := [
  .comb 2847 [(2247,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 3 2 2)])],
  .comb 2848 [(1394,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 3)])],
  .comb 2849 [(2424,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2850 [(1398,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub51 = true := by decide +kernel

def _p_Chart1_Step5_sub52 : List BankStep := [
  .comb 2851 [(2633,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2)])],
  .comb 2852 [(2426,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 2853 [(2638,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2854 [(1634,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 1 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub52 = true := by decide +kernel

def _p_Chart1_Step5_sub53 : List BankStep := [
  .comb 2855 [(2427,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2856 [(2250,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 1 1 3 3 2)])],
  .comb 2857 [(1697,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2858 [(2639,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 3 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub53 = true := by decide +kernel

def _p_Chart1_Step5_sub54 : List BankStep := [
  .comb 2859 [(2640,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 2 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2860 [(2292,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 2 2 1 3 3)])],
  .comb 2861 [(2058,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 1 2 2 2 3 2)])],
  .comb 2862 [(2431,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub54 = true := by decide +kernel

def _p_Chart1_Step5_sub55 : List BankStep := [
  .comb 2863 [(2643,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 3 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 1 3 1)])],
  .comb 2864 [(2294,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 2)])],
  .comb 2865 [(2644,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2866 [(1436,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 3 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub55 = true := by decide +kernel

def _p_Chart1_Step5_sub56 : List BankStep := [
  .comb 2867 [(2646,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 3 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2868 [(1452,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 1)])],
  .comb 2869 [(1453,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 1)])],
  .comb 2870 [(2649,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub56 = true := by decide +kernel

def _p_Chart1_Step5_sub57 : List BankStep := [
  .comb 2871 [(1457,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 2)])],
  .comb 2872 [(1458,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 2 3 2)])],
  .comb 2873 [(2652,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2874 [(2654,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub57 = true := by decide +kernel

def _p_Chart1_Step5_sub58 : List BankStep := [
  .comb 2875 [(1703,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2)])],
  .comb 2876 [(1638,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 2)])],
  .comb 2877 [(1580,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 2 3 1)])],
  .comb 2878 [(1476,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub58 = true := by decide +kernel

def _p_Chart1_Step5_sub59 : List BankStep := [
  .comb 2879 [(1477,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 2)])],
  .comb 2880 [(1643,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 3)])],
  .comb 2881 [(2660,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 2)])],
  .comb 2882 [(1644,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub59 = true := by decide +kernel

def _p_Chart1_Step5_sub60 : List BankStep := [
  .comb 2883 [(2661,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2884 [(1777,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 3 2 1 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 3 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 2 2 2 3 3)])],
  .comb 2885 [(2662,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 2)])],
  .comb 2886 [(2104,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub60 = true := by decide +kernel

def _p_Chart1_Step5_sub61 : List BankStep := [
  .comb 2887 [(2665,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2888 [(2667,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 2)])],
  .comb 2889 [(2296,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 2 2 3 1)])],
  .comb 2890 [(2297,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub61 = true := by decide +kernel

def _p_Chart1_Step5_sub62 : List BankStep := [
  .comb 2891 [(1784,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 3 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 2 2 2 3 3)])],
  .comb 2892 [(1785,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 3 3 2)])],
  .comb 2893 [(2671,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 3 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1)])],
  .comb 2894 [(2672,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 3 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub62 = true := by decide +kernel

def _p_Chart1_Step5_sub63 : List BankStep := [
  .comb 2895 [(1786,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 2)])],
  .comb 2896 [(2673,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 2 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2897 [(1515,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 4 3 1)])],
  .comb 2898 [(2675,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub63 = true := by decide +kernel

def _p_Chart1_Step5_sub64 : List BankStep := [
  .comb 2899 [(1523,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 4 3 2)])],
  .comb 2900 [(2678,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 2)])],
  .comb 2901 [(1593,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 4 3 1)])],
  .comb 2902 [(1718,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub64 = true := by decide +kernel

def _p_Chart1_Step5_sub65 : List BankStep := [
  .comb 2903 [(2682,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2904 [(1657,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 3)])],
  .comb 2905 [(2684,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 4 1 2 2 2 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2906 [(2300,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 3 3 3),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub65 = true := by decide +kernel

def _p_Chart1_Step5_sub66 : List BankStep := [
  .comb 2907 [(2111,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(678,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 4 3 1)])],
  .comb 2908 [(690,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 _p_Chart1_Step5_m0])],
  .comb 2909 [(706,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m1 2 2)])],
  .comb 2910 [(711,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub66 = true := by decide +kernel

def _p_Chart1_Step5_sub67 : List BankStep := [
  .comb 2911 [(716,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m1 1 3),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m2 1 2 2 1)])],
  .comb 2912 [(723,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 1 2 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m1 2 3)])],
  .comb 2913 [(732,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m1 1 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 1 2 2)])],
  .comb 2914 [(753,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub67 = true := by decide +kernel

def _p_Chart1_Step5_sub68 : List BankStep := [
  .comb 2915 [(756,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2916 [(1627,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 2 3 1)])],
  .comb 2917 [(1883,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 2 3 1)])],
  .comb 2918 [(840,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub68 = true := by decide +kernel

def _p_Chart1_Step5_sub69 : List BankStep := [
  .comb 2919 [(843,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 1 1 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 1)])],
  .comb 2920 [(2312,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 2 1 3 1)])],
  .comb 2921 [(2208,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 1)])],
  .comb 2922 [(1705,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub69 = true := by decide +kernel

def _p_Chart1_Step5_sub70 : List BankStep := [
  .comb 2923 [(1641,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2924 [(2493,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 1 3 1)])],
  .comb 2925 [(1919,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 2 3 1)])],
  .comb 2926 [(1888,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub70 = true := by decide +kernel

def _p_Chart1_Step5_sub71 : List BankStep := [
  .comb 2927 [(2002,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2928 [(2214,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 2)])],
  .comb 2929 [(2215,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 1)])],
  .comb 2930 [(2257,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub71 = true := by decide +kernel

def _p_Chart1_Step5_sub72 : List BankStep := [
  .comb 2931 [(2218,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 2 1)])],
  .comb 2932 [(2113,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 2 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 2 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 1 2 2)])],
  .comb 2933 [(2221,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 1 2 2)])],
  .comb 2934 [(2511,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub72 = true := by decide +kernel

def _p_Chart1_Step5_sub73 : List BankStep := [
  .comb 2935 [(2513,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2936 [(2325,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2937 [(2182,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2938 [(2226,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub73 = true := by decide +kernel

def _p_Chart1_Step5_sub74 : List BankStep := [
  .comb 2939 [(2517,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])],
  .comb 2940 [(2183,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2941 [(2227,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2942 [(2332,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub74 = true := by decide +kernel

def _p_Chart1_Step5_sub75 : List BankStep := [
  .comb 2943 [(2228,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 1 3 1)])],
  .comb 2944 [(2523,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])],
  .comb 2945 [(2524,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2946 [(2186,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub75 = true := by decide +kernel

def _p_Chart1_Step5_sub76 : List BankStep := [
  .comb 2947 [(2339,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2948 [(2192,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 1)])],
  .comb 2949 [(2237,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 2 1)])],
  .comb 2950 [(2239,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub76 = true := by decide +kernel

def _p_Chart1_Step5_sub77 : List BankStep := [
  .comb 2951 [(2240,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 0 2 1 1)])],
  .comb 2952 [(2531,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])],
  .comb 2953 [(2345,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 2)])],
  .comb 2954 [(2536,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub77 = true := by decide +kernel

def _p_Chart1_Step5_sub78 : List BankStep := [
  .comb 2955 [(2537,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 1)])],
  .comb 2956 [(2346,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 1)])],
  .comb 2957 [(2205,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 2 2)])],
  .comb 2958 [(2546,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub78 = true := by decide +kernel

def _p_Chart1_Step5_sub79 : List BankStep := [
  .comb 2959 [(2547,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 1 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])],
  .comb 2960 [(2103,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 2 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 1 1 2 2 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 1 2 2)])],
  .comb 2961 [(2351,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m2 1 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 3 2)])],
  .comb 2962 [(2555,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 1 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub79 = true := by decide +kernel

def _p_Chart1_Step5_sub80 : List BankStep := [
  .comb 2963 [(2216,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 2 1)])],
  .comb 2964 [(2354,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 1 3 3)])],
  .comb 2965 [(2558,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 2 3 3)])],
  .comb 2966 [(2355,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub80 = true := by decide +kernel

def _p_Chart1_Step5_sub81 : List BankStep := [
  .comb 2967 [(1098,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 3 1 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 3 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2968 [(2560,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 2 3 3)])],
  .comb 2969 [(2561,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 1 3 3)])],
  .comb 2970 [(2361,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub81 = true := by decide +kernel

def _p_Chart1_Step5_sub82 : List BankStep := [
  .comb 2971 [(2565,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 1 3 2)])],
  .comb 2972 [(2362,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 2)])],
  .comb 2973 [(2301,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 1 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2974 [(1666,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub82 = true := by decide +kernel

def _p_Chart1_Step5_sub83 : List BankStep := [
  .comb 2975 [(2077,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 2 3 1)])],
  .comb 2976 [(1213,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 2 2 3)])],
  .comb 2977 [(1219,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 3 1 1 2 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 0 2 1 2 2 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 2 1 1 2 2)])],
  .comb 2978 [(2367,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 1 2 2 1 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub83 = true := by decide +kernel

def _p_Chart1_Step5_sub84 : List BankStep := [
  .comb 2979 [(2369,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2980 [(2574,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 1 3 1)])],
  .comb 2981 [(2371,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 2 2 3 1)])],
  .comb 2982 [(2373,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub84 = true := by decide +kernel

def _p_Chart1_Step5_sub85 : List BankStep := [
  .comb 2983 [(2577,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2984 [(2578,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 1)])],
  .comb 2985 [(2579,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2986 [(2375,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub85 = true := by decide +kernel

def _p_Chart1_Step5_sub86 : List BankStep := [
  .comb 2987 [(2583,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2988 [(1676,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2989 [(1613,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2990 [(2379,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub86 = true := by decide +kernel

def _p_Chart1_Step5_sub87 : List BankStep := [
  .comb 2991 [(2184,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 2 3 1)])],
  .comb 2992 [(2229,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 3 1 1 3 1)])],
  .comb 2993 [(2586,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m2 2 1 3 3)])],
  .comb 2994 [(2381,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub87 = true := by decide +kernel

def _p_Chart1_Step5_sub88 : List BankStep := [
  .comb 2995 [(2185,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 2 2 3 1)])],
  .comb 2996 [(2230,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 3 1)])],
  .comb 2997 [(2232,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 3 1)])],
  .comb 2998 [(2589,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub88 = true := by decide +kernel

def _p_Chart1_Step5_sub89 : List BankStep := [
  .comb 2999 [(2590,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 2 1 3 2)])],
  .comb 3000 [(2187,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 0 3 2 1 3 1)])],
  .comb 3001 [(2385,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 1 2 3 2)])],
  .comb 3002 [(2189,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub89 = true := by decide +kernel

def _p_Chart1_Step5_sub90 : List BankStep := [
  .comb 3003 [(2234,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 1 1)])],
  .comb 3004 [(2236,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m2 0 3 2 1)])],
  .comb 3005 [(2387,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 2 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 1 3 4)])],
  .comb 3006 [(2595,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 2 2 3 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 1 2 4 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub90 = true := by decide +kernel

def _p_Chart1_Step5_sub91 : List BankStep := [
  .comb 3007 [(2092,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 0 2 1 1 2 3),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 1 1 2 2 3),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m3 0 1 1 1 2 4)])],
  .comb 3008 [(2597,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 1 2 2 3 3)])],
  .comb 3009 [(2598,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 2)])],
  .comb 3010 [(2389,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub91 = true := by decide +kernel

def _p_Chart1_Step5_sub92 : List BankStep := [
  .comb 3011 [(2600,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 3012 [(1301,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 3013 [(2603,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 2 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 3 3 2)])],
  .comb 3014 [(1748,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub92 = true := by decide +kernel

def _p_Chart1_Step5_sub93 : List BankStep := [
  .comb 3015 [(1689,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 1)])],
  .comb 3016 [(2282,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 3017 [(2610,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 3018 [(2399,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub93 = true := by decide +kernel

def _p_Chart1_Step5_sub94 : List BankStep := [
  .comb 3019 [(1328,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 3020 [(1749,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 3021 [(2400,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 3022 [(2138,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub94 = true := by decide +kernel

def _p_Chart1_Step5_sub95 : List BankStep := [
  .comb 3023 [(2613,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 3)])],
  .comb 3024 [(2402,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 4)])],
  .comb 3025 [(2404,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 3)])],
  .comb 3026 [(1347,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub95 = true := by decide +kernel

def _p_Chart1_Step5_sub96 : List BankStep := [
  .comb 3027 [(1348,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 2 3 1)])],
  .comb 3028 [(1349,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 3 2 2 3 1)])],
  .comb 3029 [(2408,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 2 3 3),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m3 1 2 2 1 3 4)])],
  .comb 3030 [(2409,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub96 = true := by decide +kernel

def _p_Chart1_Step5_sub97 : List BankStep := [
  .comb 3031 [(2618,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 2 2 3 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 1 2 4 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 1 2 3 3 3)])],
  .comb 3032 [(2411,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 2 2 1 3 3)])],
  .comb 3033 [(2412,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 1 3 3)])],
  .comb 3034 [(2413,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 4 2 1 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m3 1 3 2 2 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m3 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub97 = true := by decide +kernel

def _p_Chart1_Step5_sub98 : List BankStep := [
  .comb 3035 [(2620,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 3)])],
  .comb 3036 [(2624,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 3037 [(2417,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 3 2 1 3 2)])],
  .comb 3038 [(2625,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub98 = true := by decide +kernel

def _p_Chart1_Step5_sub99 : List BankStep := [
  .comb 3039 [(1761,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 3040 [(1762,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 1 1 1 2 4 3 1)])],
  .comb 3041 [(1763,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tN 0 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step5_tN 1 (_p_Chart1_Step5_m4 0 1 1 3 2 2 3 1)])],
  .comb 3042 [(1695,[_p_Chart1_Step5_tN 0 _p_Chart1_Step5_m0]),(688,[_p_Chart1_Step5_tP 1 (_p_Chart1_Step5_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step5_tP 2 (_p_Chart1_Step5_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step5_sub99 = true := by decide +kernel

def stepChunk5 : List BankStep := _p_Chart1_Step5_sub0 ++ _p_Chart1_Step5_sub1 ++ _p_Chart1_Step5_sub2 ++ _p_Chart1_Step5_sub3 ++ _p_Chart1_Step5_sub4 ++ _p_Chart1_Step5_sub5 ++ _p_Chart1_Step5_sub6 ++ _p_Chart1_Step5_sub7 ++ _p_Chart1_Step5_sub8 ++ _p_Chart1_Step5_sub9 ++ _p_Chart1_Step5_sub10 ++ _p_Chart1_Step5_sub11 ++ _p_Chart1_Step5_sub12 ++ _p_Chart1_Step5_sub13 ++ _p_Chart1_Step5_sub14 ++ _p_Chart1_Step5_sub15 ++ _p_Chart1_Step5_sub16 ++ _p_Chart1_Step5_sub17 ++ _p_Chart1_Step5_sub18 ++ _p_Chart1_Step5_sub19 ++ _p_Chart1_Step5_sub20 ++ _p_Chart1_Step5_sub21 ++ _p_Chart1_Step5_sub22 ++ _p_Chart1_Step5_sub23 ++ _p_Chart1_Step5_sub24 ++ _p_Chart1_Step5_sub25 ++ _p_Chart1_Step5_sub26 ++ _p_Chart1_Step5_sub27 ++ _p_Chart1_Step5_sub28 ++ _p_Chart1_Step5_sub29 ++ _p_Chart1_Step5_sub30 ++ _p_Chart1_Step5_sub31 ++ _p_Chart1_Step5_sub32 ++ _p_Chart1_Step5_sub33 ++ _p_Chart1_Step5_sub34 ++ _p_Chart1_Step5_sub35 ++ _p_Chart1_Step5_sub36 ++ _p_Chart1_Step5_sub37 ++ _p_Chart1_Step5_sub38 ++ _p_Chart1_Step5_sub39 ++ _p_Chart1_Step5_sub40 ++ _p_Chart1_Step5_sub41 ++ _p_Chart1_Step5_sub42 ++ _p_Chart1_Step5_sub43 ++ _p_Chart1_Step5_sub44 ++ _p_Chart1_Step5_sub45 ++ _p_Chart1_Step5_sub46 ++ _p_Chart1_Step5_sub47 ++ _p_Chart1_Step5_sub48 ++ _p_Chart1_Step5_sub49 ++ _p_Chart1_Step5_sub50 ++ _p_Chart1_Step5_sub51 ++ _p_Chart1_Step5_sub52 ++ _p_Chart1_Step5_sub53 ++ _p_Chart1_Step5_sub54 ++ _p_Chart1_Step5_sub55 ++ _p_Chart1_Step5_sub56 ++ _p_Chart1_Step5_sub57 ++ _p_Chart1_Step5_sub58 ++ _p_Chart1_Step5_sub59 ++ _p_Chart1_Step5_sub60 ++ _p_Chart1_Step5_sub61 ++ _p_Chart1_Step5_sub62 ++ _p_Chart1_Step5_sub63 ++ _p_Chart1_Step5_sub64 ++ _p_Chart1_Step5_sub65 ++ _p_Chart1_Step5_sub66 ++ _p_Chart1_Step5_sub67 ++ _p_Chart1_Step5_sub68 ++ _p_Chart1_Step5_sub69 ++ _p_Chart1_Step5_sub70 ++ _p_Chart1_Step5_sub71 ++ _p_Chart1_Step5_sub72 ++ _p_Chart1_Step5_sub73 ++ _p_Chart1_Step5_sub74 ++ _p_Chart1_Step5_sub75 ++ _p_Chart1_Step5_sub76 ++ _p_Chart1_Step5_sub77 ++ _p_Chart1_Step5_sub78 ++ _p_Chart1_Step5_sub79 ++ _p_Chart1_Step5_sub80 ++ _p_Chart1_Step5_sub81 ++ _p_Chart1_Step5_sub82 ++ _p_Chart1_Step5_sub83 ++ _p_Chart1_Step5_sub84 ++ _p_Chart1_Step5_sub85 ++ _p_Chart1_Step5_sub86 ++ _p_Chart1_Step5_sub87 ++ _p_Chart1_Step5_sub88 ++ _p_Chart1_Step5_sub89 ++ _p_Chart1_Step5_sub90 ++ _p_Chart1_Step5_sub91 ++ _p_Chart1_Step5_sub92 ++ _p_Chart1_Step5_sub93 ++ _p_Chart1_Step5_sub94 ++ _p_Chart1_Step5_sub95 ++ _p_Chart1_Step5_sub96 ++ _p_Chart1_Step5_sub97 ++ _p_Chart1_Step5_sub98 ++ _p_Chart1_Step5_sub99

theorem step5_ok : checkStepChunk bank (deg3Guards 1) stepChunk5 = true := by
  unfold stepChunk5 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
