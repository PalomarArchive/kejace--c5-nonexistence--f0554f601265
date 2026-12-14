module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step5_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step5_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step5_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step5_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step5_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step5_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step5_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step5_sub0 : List BankStep := [
  .comb 2604 [(2416,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 2 3 1)])],
  .comb 2605 [(2418,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 2)])],
  .comb 2606 [(2085,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 1)])],
  .comb 2607 [(2419,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub0 = true := by decide +kernel

def _p_Chart0_Step5_sub1 : List BankStep := [
  .comb 2608 [(2050,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 2 2 2)])],
  .comb 2609 [(1904,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 2 1)])],
  .comb 2610 [(2254,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2611 [(2423,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub1 = true := by decide +kernel

def _p_Chart0_Step5_sub2 : List BankStep := [
  .comb 2612 [(2426,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2613 [(1681,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2614 [(1682,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 2)])],
  .comb 2615 [(1683,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub2 = true := by decide +kernel

def _p_Chart0_Step5_sub3 : List BankStep := [
  .comb 2616 [(2128,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 3)])],
  .comb 2617 [(1945,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 3 3 2)])],
  .comb 2618 [(2257,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 2 1)])],
  .comb 2619 [(2131,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub3 = true := by decide +kernel

def _p_Chart0_Step5_sub4 : List BankStep := [
  .comb 2620 [(1946,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 2 3 3 2)])],
  .comb 2621 [(2261,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 1)])],
  .comb 2622 [(2132,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 1 3 3)])],
  .comb 2623 [(2133,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub4 = true := by decide +kernel

def _p_Chart0_Step5_sub5 : List BankStep := [
  .comb 2624 [(2134,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2625 [(2135,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 1 3 2)])],
  .comb 2626 [(2136,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 1 3 2)])],
  .comb 2627 [(1948,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub5 = true := by decide +kernel

def _p_Chart0_Step5_sub6 : List BankStep := [
  .comb 2628 [(2434,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 1 1)])],
  .comb 2629 [(1952,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 2 2 3 2)])],
  .comb 2630 [(1953,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 3 3 1)])],
  .comb 2631 [(2017,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub6 = true := by decide +kernel

def _p_Chart0_Step5_sub7 : List BankStep := [
  .comb 2632 [(1881,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2633 [(2021,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 2 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 4 2 1)])],
  .comb 2634 [(1754,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 1 1 2 3 3)])],
  .comb 2635 [(1915,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 3 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub7 = true := by decide +kernel

def _p_Chart0_Step5_sub8 : List BankStep := [
  .comb 2636 [(1688,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2637 [(2441,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2638 [(1230,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 1)])],
  .comb 2639 [(2268,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub8 = true := by decide +kernel

def _p_Chart0_Step5_sub9 : List BankStep := [
  .comb 2640 [(1234,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 1)])],
  .comb 2641 [(2444,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2642 [(2270,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 3 3 2)])],
  .comb 2643 [(2446,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub9 = true := by decide +kernel

def _p_Chart0_Step5_sub10 : List BankStep := [
  .comb 2644 [(1242,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2645 [(1624,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1)])],
  .comb 2646 [(2448,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2647 [(2274,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub10 = true := by decide +kernel

def _p_Chart0_Step5_sub11 : List BankStep := [
  .comb 2648 [(2451,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 2 3 2)])],
  .comb 2649 [(1253,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 4 3 1)])],
  .comb 2650 [(1498,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 2 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 4 2 1)])],
  .comb 2651 [(2100,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 2 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub11 = true := by decide +kernel

def _p_Chart0_Step5_sub12 : List BankStep := [
  .comb 2652 [(2101,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 3 2 1)])],
  .comb 2653 [(1270,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2)])],
  .comb 2654 [(2284,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 2)])],
  .comb 2655 [(1278,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub12 = true := by decide +kernel

def _p_Chart0_Step5_sub13 : List BankStep := [
  .comb 2656 [(2459,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2)])],
  .comb 2657 [(2293,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 3 3 2)])],
  .comb 2658 [(2465,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2659 [(1307,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub13 = true := by decide +kernel

def _p_Chart0_Step5_sub14 : List BankStep := [
  .comb 2660 [(2468,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2661 [(1504,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 1)])],
  .comb 2662 [(2104,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1)])],
  .comb 2663 [(2469,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub14 = true := by decide +kernel

def _p_Chart0_Step5_sub15 : List BankStep := [
  .comb 2664 [(1319,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 1)])],
  .comb 2665 [(1507,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 3 2 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 4 2 2)])],
  .comb 2666 [(2105,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 3 2 2)])],
  .comb 2667 [(1330,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub15 = true := by decide +kernel

def _p_Chart0_Step5_sub16 : List BankStep := [
  .comb 2668 [(2301,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2669 [(1334,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2)])],
  .comb 2670 [(2475,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2)])],
  .comb 2671 [(2303,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub16 = true := by decide +kernel

def _p_Chart0_Step5_sub17 : List BankStep := [
  .comb 2672 [(2480,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2673 [(1573,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 1 1 3 3 3)])],
  .comb 2674 [(2304,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2675 [(2110,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub17 = true := by decide +kernel

def _p_Chart0_Step5_sub18 : List BankStep := [
  .comb 2676 [(1637,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2677 [(2481,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 3 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2)])],
  .comb 2678 [(2482,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 2 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2679 [(2149,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub18 = true := by decide +kernel

def _p_Chart0_Step5_sub19 : List BankStep := [
  .comb 2680 [(1967,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 1 2 2 2 3 2)])],
  .comb 2681 [(2308,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 2 1 2 2 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2682 [(2485,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 3 1 1 2 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 1 3 1)])],
  .comb 2683 [(2151,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub19 = true := by decide +kernel

def _p_Chart0_Step5_sub20 : List BankStep := [
  .comb 2684 [(2486,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2685 [(1372,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 2 3 3)])],
  .comb 2686 [(2488,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 1 2 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2687 [(1388,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub20 = true := by decide +kernel

def _p_Chart0_Step5_sub21 : List BankStep := [
  .comb 2688 [(1389,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 1)])],
  .comb 2689 [(2491,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2690 [(1393,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 2)])],
  .comb 2691 [(1394,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub21 = true := by decide +kernel

def _p_Chart0_Step5_sub22 : List BankStep := [
  .comb 2692 [(2494,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2693 [(2496,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2694 [(1643,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2)])],
  .comb 2695 [(1577,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub22 = true := by decide +kernel

def _p_Chart0_Step5_sub23 : List BankStep := [
  .comb 2696 [(1517,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 2 3 1)])],
  .comb 2697 [(1412,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 4 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 3)])],
  .comb 2698 [(1413,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 2)])],
  .comb 2699 [(1582,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub23 = true := by decide +kernel

def _p_Chart0_Step5_sub24 : List BankStep := [
  .comb 2700 [(2502,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 2)])],
  .comb 2701 [(1583,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2)])],
  .comb 2702 [(2503,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 2)])],
  .comb 2703 [(2504,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 3 1 2 2 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 3 1 2 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 2 1 3 2 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub24 = true := by decide +kernel

def _p_Chart0_Step5_sub25 : List BankStep := [
  .comb 2704 [(2505,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 3 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2705 [(2506,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 1 3 2)])],
  .comb 2706 [(1998,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 2 2)])],
  .comb 2707 [(2509,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub25 = true := by decide +kernel

def _p_Chart0_Step5_sub26 : List BankStep := [
  .comb 2708 [(2511,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 2)])],
  .comb 2709 [(2155,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 2 2 3 1)])],
  .comb 2710 [(2156,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2711 [(1727,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 3 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub26 = true := by decide +kernel

def _p_Chart0_Step5_sub27 : List BankStep := [
  .comb 2712 [(1728,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 3 3 2)])],
  .comb 2713 [(2515,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 3 2 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1)])],
  .comb 2714 [(2516,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 3 1 2 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 2 2)])],
  .comb 2715 [(1729,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub27 = true := by decide +kernel

def _p_Chart0_Step5_sub28 : List BankStep := [
  .comb 2716 [(2517,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2717 [(1453,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 4 3 1)])],
  .comb 2718 [(2519,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 2)])],
  .comb 2719 [(1461,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub28 = true := by decide +kernel

def _p_Chart0_Step5_sub29 : List BankStep := [
  .comb 2720 [(2522,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 2)])],
  .comb 2721 [(1532,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 4 3 1)])],
  .comb 2722 [(1659,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 4)])],
  .comb 2723 [(2526,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 4 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub29 = true := by decide +kernel

def _p_Chart0_Step5_sub30 : List BankStep := [
  .comb 2724 [(1597,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 3 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 3)])],
  .comb 2725 [(2528,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 4 1 2 2 2 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 3 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2726 [(2160,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 3 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m2 2 2 3 4)])],
  .comb 2727 [(2005,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(639,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub30 = true := by decide +kernel

def _p_Chart0_Step5_sub31 : List BankStep := [
  .comb 2728 [(651,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 _p_Chart0_Step5_m0])],
  .comb 2729 [(669,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m1 2 2)])],
  .comb 2730 [(713,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 3 3 1)])],
  .comb 2731 [(716,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub31 = true := by decide +kernel

def _p_Chart0_Step5_sub32 : List BankStep := [
  .comb 2732 [(743,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 3 3 1)])],
  .comb 2733 [(1630,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2734 [(803,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 1 2 3)])],
  .comb 2735 [(806,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 1 1 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub32 = true := by decide +kernel

def _p_Chart0_Step5_sub33 : List BankStep := [
  .comb 2736 [(2174,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 2 1 3 1)])],
  .comb 2737 [(2111,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 1 1 1)])],
  .comb 2738 [(1645,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2739 [(1580,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub33 = true := by decide +kernel

def _p_Chart0_Step5_sub34 : List BankStep := [
  .comb 2740 [(2179,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2741 [(1858,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 2 3 1)])],
  .comb 2742 [(1767,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2743 [(1932,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub34 = true := by decide +kernel

def _p_Chart0_Step5_sub35 : List BankStep := [
  .comb 2744 [(2077,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 2 2)])],
  .comb 2745 [(2118,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 2)])],
  .comb 2746 [(2079,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 1 2 1)])],
  .comb 2747 [(2081,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 2 1 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub35 = true := by decide +kernel

def _p_Chart0_Step5_sub36 : List BankStep := [
  .comb 2748 [(2189,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m1 3 3)])],
  .comb 2749 [(2375,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2750 [(2376,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2751 [(2190,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub36 = true := by decide +kernel

def _p_Chart0_Step5_sub37 : List BankStep := [
  .comb 2752 [(908,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 2 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 2 2 2)])],
  .comb 2753 [(2378,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2754 [(2194,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2755 [(2051,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub37 = true := by decide +kernel

def _p_Chart0_Step5_sub38 : List BankStep := [
  .comb 2756 [(2086,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2757 [(2382,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2758 [(2198,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2759 [(2052,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub38 = true := by decide +kernel

def _p_Chart0_Step5_sub39 : List BankStep := [
  .comb 2760 [(2087,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2761 [(2202,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 1 3 2)])],
  .comb 2762 [(2088,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 1 3 1)])],
  .comb 2763 [(2388,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub39 = true := by decide +kernel

def _p_Chart0_Step5_sub40 : List BankStep := [
  .comb 2764 [(2389,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2765 [(2054,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 3 1)])],
  .comb 2766 [(2210,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2767 [(2211,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub40 = true := by decide +kernel

def _p_Chart0_Step5_sub41 : List BankStep := [
  .comb 2768 [(2096,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 2 1)])],
  .comb 2769 [(2098,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 2 2 1)])],
  .comb 2770 [(2397,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 2)])],
  .comb 2771 [(2398,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub41 = true := by decide +kernel

def _p_Chart0_Step5_sub42 : List BankStep := [
  .comb 2772 [(2217,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 1)])],
  .comb 2773 [(2070,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 2)])],
  .comb 2774 [(2109,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 2 1)])],
  .comb 2775 [(2220,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub42 = true := by decide +kernel

def _p_Chart0_Step5_sub43 : List BankStep := [
  .comb 2776 [(2116,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 2 1)])],
  .comb 2777 [(2404,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2778 [(2406,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 3)])],
  .comb 2779 [(2227,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub43 = true := by decide +kernel

def _p_Chart0_Step5_sub44 : List BankStep := [
  .comb 2780 [(1040,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2781 [(2408,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 2 3 3)])],
  .comb 2782 [(2231,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 2 3 3)])],
  .comb 2783 [(2233,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub44 = true := by decide +kernel

def _p_Chart0_Step5_sub45 : List BankStep := [
  .comb 2784 [(1740,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2785 [(2412,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 1 3 2)])],
  .comb 2786 [(2235,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 3 2)])],
  .comb 2787 [(1667,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 1 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub45 = true := by decide +kernel

def _p_Chart0_Step5_sub46 : List BankStep := [
  .comb 2788 [(2161,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2789 [(1976,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 2 3 1)])],
  .comb 2790 [(1145,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 1 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 2 1 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 2 1)])],
  .comb 2791 [(2242,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 1 2 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub46 = true := by decide +kernel

def _p_Chart0_Step5_sub47 : List BankStep := [
  .comb 2792 [(1155,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 3 2 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 2 1 1 2 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m2 0 2 2 3)])],
  .comb 2793 [(2244,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2794 [(2417,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 3 1)])],
  .comb 2795 [(2246,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub47 = true := by decide +kernel

def _p_Chart0_Step5_sub48 : List BankStep := [
  .comb 2796 [(2248,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2797 [(2249,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 1 3 1)])],
  .comb 2798 [(2420,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2799 [(2421,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub48 = true := by decide +kernel

def _p_Chart0_Step5_sub49 : List BankStep := [
  .comb 2800 [(2251,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2801 [(2252,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2802 [(2425,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2803 [(1614,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub49 = true := by decide +kernel

def _p_Chart0_Step5_sub50 : List BankStep := [
  .comb 2804 [(1552,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2805 [(2256,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 3)])],
  .comb 2806 [(2089,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 1 3 1)])],
  .comb 2807 [(2428,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub50 = true := by decide +kernel

def _p_Chart0_Step5_sub51 : List BankStep := [
  .comb 2808 [(2258,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 3)])],
  .comb 2809 [(2053,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 2 2 3 1)])],
  .comb 2810 [(2090,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 3 1)])],
  .comb 2811 [(2091,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub51 = true := by decide +kernel

def _p_Chart0_Step5_sub52 : List BankStep := [
  .comb 2812 [(2431,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m1 3 3)])],
  .comb 2813 [(2432,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 2 1 3 2)])],
  .comb 2814 [(2055,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 2 1 3 1)])],
  .comb 2815 [(2262,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub52 = true := by decide +kernel

def _p_Chart0_Step5_sub53 : List BankStep := [
  .comb 2816 [(2057,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 2 2)])],
  .comb 2817 [(2093,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 1 1)])],
  .comb 2818 [(2095,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 3 2 1)])],
  .comb 2819 [(2264,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub53 = true := by decide +kernel

def _p_Chart0_Step5_sub54 : List BankStep := [
  .comb 2820 [(2437,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 2 2 3 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 3 3 2)])],
  .comb 2821 [(1989,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 2 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 1 1 2 2 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 1 1 1 2 4)])],
  .comb 2822 [(2439,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 1 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 3)])],
  .comb 2823 [(2440,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub54 = true := by decide +kernel

def _p_Chart0_Step5_sub55 : List BankStep := [
  .comb 2824 [(2266,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2)])],
  .comb 2825 [(2442,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 2826 [(1237,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2827 [(2445,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub55 = true := by decide +kernel

def _p_Chart0_Step5_sub56 : List BankStep := [
  .comb 2828 [(1691,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2829 [(1627,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 1)])],
  .comb 2830 [(2140,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2831 [(2452,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub56 = true := by decide +kernel

def _p_Chart0_Step5_sub57 : List BankStep := [
  .comb 2832 [(2276,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 3)])],
  .comb 2833 [(1264,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2834 [(1692,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2835 [(2277,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub57 = true := by decide +kernel

def _p_Chart0_Step5_sub58 : List BankStep := [
  .comb 2836 [(2025,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2837 [(2455,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 3)])],
  .comb 2838 [(2279,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 4)])],
  .comb 2839 [(2281,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub58 = true := by decide +kernel

def _p_Chart0_Step5_sub59 : List BankStep := [
  .comb 2840 [(1283,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 1)])],
  .comb 2841 [(1284,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 1)])],
  .comb 2842 [(1285,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 4 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 1)])],
  .comb 2843 [(2285,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub59 = true := by decide +kernel

def _p_Chart0_Step5_sub60 : List BankStep := [
  .comb 2844 [(2286,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 4)])],
  .comb 2845 [(2460,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 2 2 3 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 1 2 4 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 3 3 3)])],
  .comb 2846 [(2288,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 3)])],
  .comb 2847 [(2289,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub60 = true := by decide +kernel

def _p_Chart0_Step5_sub61 : List BankStep := [
  .comb 2848 [(2290,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 4 2 1 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 1 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 3 2 1 3 3)])],
  .comb 2849 [(2462,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 3)])],
  .comb 2850 [(2466,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 2851 [(2294,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub61 = true := by decide +kernel

def _p_Chart0_Step5_sub62 : List BankStep := [
  .comb 2852 [(2467,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2853 [(1704,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2854 [(1705,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 1)])],
  .comb 2855 [(1706,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub62 = true := by decide +kernel

def _p_Chart0_Step5_sub63 : List BankStep := [
  .comb 2856 [(1635,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 2857 [(2146,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2858 [(1570,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 4 1 1 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 1)])],
  .comb 2859 [(2029,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub63 = true := by decide +kernel

def _p_Chart0_Step5_sub64 : List BankStep := [
  .comb 2860 [(1327,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 1 2 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 2 1 2 2 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 2 1 1 2 4)])],
  .comb 2861 [(1329,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 4 1 1 2 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 2 2 2)])],
  .comb 2862 [(2473,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 3)])],
  .comb 2863 [(1337,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub64 = true := by decide +kernel

def _p_Chart0_Step5_sub65 : List BankStep := [
  .comb 2864 [(2476,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 3)])],
  .comb 2865 [(2477,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 2)])],
  .comb 2866 [(2479,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2)])],
  .comb 2867 [(1710,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub65 = true := by decide +kernel

def _p_Chart0_Step5_sub66 : List BankStep := [
  .comb 2868 [(1640,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 1)])],
  .comb 2869 [(2148,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 1)])],
  .comb 2870 [(2305,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 1 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2871 [(2073,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub66 = true := by decide +kernel

def _p_Chart0_Step5_sub67 : List BankStep := [
  .comb 2872 [(2487,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 2 3 3)])],
  .comb 2873 [(2309,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 3 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 3 3)])],
  .comb 2874 [(2489,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2875 [(2490,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub67 = true := by decide +kernel

def _p_Chart0_Step5_sub68 : List BankStep := [
  .comb 2876 [(2492,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 3)])],
  .comb 2877 [(2493,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2878 [(2312,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 4)])],
  .comb 2879 [(2313,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub68 = true := by decide +kernel

def _p_Chart0_Step5_sub69 : List BankStep := [
  .comb 2880 [(2314,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 4)])],
  .comb 2881 [(2495,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 3)])],
  .comb 2882 [(2317,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 4 2 1 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 3)])],
  .comb 2883 [(2318,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub69 = true := by decide +kernel

def _p_Chart0_Step5_sub70 : List BankStep := [
  .comb 2884 [(2497,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 2 3 3)])],
  .comb 2885 [(2498,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 4 1 1 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 2)])],
  .comb 2886 [(2499,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 2)])],
  .comb 2887 [(2500,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub70 = true := by decide +kernel

def _p_Chart0_Step5_sub71 : List BankStep := [
  .comb 2888 [(2501,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 3)])],
  .comb 2889 [(2319,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 2)])],
  .comb 2890 [(2322,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 2)])],
  .comb 2891 [(2326,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub71 = true := by decide +kernel

def _p_Chart0_Step5_sub72 : List BankStep := [
  .comb 2892 [(2327,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])],
  .comb 2893 [(2507,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2894 [(2508,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2895 [(2510,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub72 = true := by decide +kernel

def _p_Chart0_Step5_sub73 : List BankStep := [
  .comb 2896 [(2330,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 2 2 3 1)])],
  .comb 2897 [(2512,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 2 3 3)])],
  .comb 2898 [(2513,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 2 1 3 3)])],
  .comb 2899 [(2514,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub73 = true := by decide +kernel

def _p_Chart0_Step5_sub74 : List BankStep := [
  .comb 2900 [(2331,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 3 3)])],
  .comb 2901 [(2332,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 2 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 2)])],
  .comb 2902 [(2333,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 1 3 2)])],
  .comb 2903 [(2518,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub74 = true := by decide +kernel

def _p_Chart0_Step5_sub75 : List BankStep := [
  .comb 2904 [(2337,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 4)])],
  .comb 2905 [(2520,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 2 2 3 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 1 2 4 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 4)])],
  .comb 2906 [(2521,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 3 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 2 2 3 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 4 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 4)])],
  .comb 2907 [(2339,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 4 2 1 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 3 2 2 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub75 = true := by decide +kernel

def _p_Chart0_Step5_sub76 : List BankStep := [
  .comb 2908 [(2340,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 4)])],
  .comb 2909 [(2523,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 2 2 3 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 1 2 4 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 3)])],
  .comb 2910 [(2342,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 4 1 3 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 4 2 1 3 2),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 3 2 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 3)])],
  .comb 2911 [(2524,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 4 1 1 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 1 2 4 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub76 = true := by decide +kernel

def _p_Chart0_Step5_sub77 : List BankStep := [
  .comb 2912 [(2343,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 4 1 3 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 4 2 1 3 1),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m4 0 3 1 3 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 3 2 1 3 2)])],
  .comb 2913 [(2525,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 4 1 1 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 2 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 3 3 3)])],
  .comb 2914 [(2344,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 3 1 1 2 1 3 4)])],
  .comb 2915 [(2527,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 4 1 1 2 1 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub77 = true := by decide +kernel

def _p_Chart0_Step5_sub78 : List BankStep := [
  .comb 2916 [(2347,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 1 3 4)])],
  .comb 2917 [(2529,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 4 1 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 1 2 3 1)])],
  .comb 2918 [(2530,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 2 (_p_Chart0_Step5_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step5_tN 3 (_p_Chart0_Step5_m3 0 1 2 4 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 3 3 2)])],
  .comb 2919 [(2348,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 3 1),_p_Chart0_Step5_tN 3 (_p_Chart0_Step5_m3 0 1 1 4 3 1),_p_Chart0_Step5_tN 2 (_p_Chart0_Step5_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub78 = true := by decide +kernel

def _p_Chart0_Step5_sub79 : List BankStep := [
  .comb 2920 [(2349,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 3 3),_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 1 1 2 3 3)])],
  .comb 2921 [(2531,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m3 0 3 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 2 1 3 2)])],
  .comb 2922 [(2350,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 4 1 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 2 3 1)])],
  .comb 2923 [(2532,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(649,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub79 = true := by decide +kernel

def _p_Chart0_Step5_sub80 : List BankStep := [
  .comb 2924 [(655,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0])],
  .comb 2925 [(671,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 1 2 1)])],
  .comb 2926 [(673,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 1 1 1)])],
  .comb 2927 [(719,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub80 = true := by decide +kernel

def _p_Chart0_Step5_sub81 : List BankStep := [
  .comb 2928 [(722,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2929 [(1694,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 1 3 1)])],
  .comb 2930 [(767,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 1 3 1)])],
  .comb 2931 [(770,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub81 = true := by decide +kernel

def _p_Chart0_Step5_sub82 : List BankStep := [
  .comb 2932 [(1566,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 3 3 1)])],
  .comb 2933 [(809,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 1 1 3),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 1)])],
  .comb 2934 [(2175,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 2 1 3 1)])],
  .comb 2935 [(2548,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub82 = true := by decide +kernel

def _p_Chart0_Step5_sub83 : List BankStep := [
  .comb 2936 [(1715,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])],
  .comb 2937 [(1581,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1)])],
  .comb 2938 [(1827,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 2 3 1)])],
  .comb 2939 [(2183,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub83 = true := by decide +kernel

def _p_Chart0_Step5_sub84 : List BankStep := [
  .comb 2940 [(2153,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2941 [(1972,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 3 1)])],
  .comb 2942 [(2002,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 1 2 1)])],
  .comb 2943 [(2003,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub84 = true := by decide +kernel

def _p_Chart0_Step5_sub85 : List BankStep := [
  .comb 2944 [(2119,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 2)])],
  .comb 2945 [(2746,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 2 2 2)])],
  .comb 2946 [(2747,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 1 1 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 1 2 2)])],
  .comb 2947 [(905,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub85 = true := by decide +kernel

def _p_Chart0_Step5_sub86 : List BankStep := [
  .comb 2948 [(2193,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 2 (_p_Chart0_Step5_m3 0 1 1 2 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 3 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 2)])],
  .comb 2949 [(2563,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2950 [(2195,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2)])],
  .comb 2951 [(1979,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub86 = true := by decide +kernel

def _p_Chart0_Step5_sub87 : List BankStep := [
  .comb 2952 [(2756,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])],
  .comb 2953 [(2199,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2954 [(2760,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2955 [(2569,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub87 = true := by decide +kernel

def _p_Chart0_Step5_sub88 : List BankStep := [
  .comb 2956 [(2203,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 1 3 2)])],
  .comb 2957 [(1980,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 2 3 1)])],
  .comb 2958 [(2762,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 2 1 3 1)])],
  .comb 2959 [(2573,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub88 = true := by decide +kernel

def _p_Chart0_Step5_sub89 : List BankStep := [
  .comb 2960 [(2574,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2961 [(1983,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2962 [(2212,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2963 [(2213,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub89 = true := by decide +kernel

def _p_Chart0_Step5_sub90 : List BankStep := [
  .comb 2964 [(1988,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 1 2 2)])],
  .comb 2965 [(2768,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 1 2 1)])],
  .comb 2966 [(2769,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 0 2 2 1)])],
  .comb 2967 [(2583,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub90 = true := by decide +kernel

def _p_Chart0_Step5_sub91 : List BankStep := [
  .comb 2968 [(2215,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 2 2 3 1)])],
  .comb 2969 [(2216,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2970 [(2066,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 2 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 1 2 2)])],
  .comb 2971 [(2072,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub91 = true := by decide +kernel

def _p_Chart0_Step5_sub92 : List BankStep := [
  .comb 2972 [(2108,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 2 1)])],
  .comb 2973 [(2112,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 1)])],
  .comb 2974 [(2222,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 1 3 2)])],
  .comb 2975 [(2224,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub92 = true := by decide +kernel

def _p_Chart0_Step5_sub93 : List BankStep := [
  .comb 2976 [(2117,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 2 1)])],
  .comb 2977 [(2228,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 3 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 3)])],
  .comb 2978 [(1036,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 3 2 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 3 3 1)])],
  .comb 2979 [(2780,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 3 1 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 3 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub93 = true := by decide +kernel

def _p_Chart0_Step5_sub94 : List BankStep := [
  .comb 2980 [(2784,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1)])],
  .comb 2981 [(2237,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 1 3 3)])],
  .comb 2982 [(1666,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 3 3 1)])],
  .comb 2983 [(2787,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 3 1 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 2 1 2 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub94 = true := by decide +kernel

def _p_Chart0_Step5_sub95 : List BankStep := [
  .comb 2984 [(2597,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 3 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 3 3 2)])],
  .comb 2985 [(2240,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 3 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m2 1 2 3 2)])],
  .comb 2986 [(2788,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 1 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 1),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2987 [(1940,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 2 2 1 3 1),_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub95 = true := by decide +kernel

def _p_Chart0_Step5_sub96 : List BankStep := [
  .comb 2988 [(1141,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 3 2 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 1 2 2 3)])],
  .comb 2989 [(2790,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 3 1 2),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m2 0 2 1 3),_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 1 2 2 1)])],
  .comb 2990 [(2602,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 2 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step5_tN 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 3)])],
  .comb 2991 [(2793,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub96 = true := by decide +kernel

def _p_Chart0_Step5_sub97 : List BankStep := [
  .comb 2992 [(2795,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 1 2 2 1 3 1)])],
  .comb 2993 [(2606,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m3 0 1 1 2 3 1)])],
  .comb 2994 [(2796,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2995 [(2797,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub97 = true := by decide +kernel

def _p_Chart0_Step5_sub98 : List BankStep := [
  .comb 2996 [(2608,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m3 0 1 1 2 3 1)])],
  .comb 2997 [(2609,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 2998 [(2250,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 2 2 2 3 2)])],
  .comb 2999 [(2800,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub98 = true := by decide +kernel

def _p_Chart0_Step5_sub99 : List BankStep := [
  .comb 3000 [(2613,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tN 0 (_p_Chart0_Step5_m4 0 1 1 1 2 1 3 1)])],
  .comb 3001 [(2614,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 1 3 2)])],
  .comb 3002 [(2804,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])],
  .comb 3003 [(1684,[_p_Chart0_Step5_tN 0 _p_Chart0_Step5_m0]),(653,[_p_Chart0_Step5_tP 1 (_p_Chart0_Step5_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step5_sub99 = true := by decide +kernel

def stepChunk5 : List BankStep := _p_Chart0_Step5_sub0 ++ _p_Chart0_Step5_sub1 ++ _p_Chart0_Step5_sub2 ++ _p_Chart0_Step5_sub3 ++ _p_Chart0_Step5_sub4 ++ _p_Chart0_Step5_sub5 ++ _p_Chart0_Step5_sub6 ++ _p_Chart0_Step5_sub7 ++ _p_Chart0_Step5_sub8 ++ _p_Chart0_Step5_sub9 ++ _p_Chart0_Step5_sub10 ++ _p_Chart0_Step5_sub11 ++ _p_Chart0_Step5_sub12 ++ _p_Chart0_Step5_sub13 ++ _p_Chart0_Step5_sub14 ++ _p_Chart0_Step5_sub15 ++ _p_Chart0_Step5_sub16 ++ _p_Chart0_Step5_sub17 ++ _p_Chart0_Step5_sub18 ++ _p_Chart0_Step5_sub19 ++ _p_Chart0_Step5_sub20 ++ _p_Chart0_Step5_sub21 ++ _p_Chart0_Step5_sub22 ++ _p_Chart0_Step5_sub23 ++ _p_Chart0_Step5_sub24 ++ _p_Chart0_Step5_sub25 ++ _p_Chart0_Step5_sub26 ++ _p_Chart0_Step5_sub27 ++ _p_Chart0_Step5_sub28 ++ _p_Chart0_Step5_sub29 ++ _p_Chart0_Step5_sub30 ++ _p_Chart0_Step5_sub31 ++ _p_Chart0_Step5_sub32 ++ _p_Chart0_Step5_sub33 ++ _p_Chart0_Step5_sub34 ++ _p_Chart0_Step5_sub35 ++ _p_Chart0_Step5_sub36 ++ _p_Chart0_Step5_sub37 ++ _p_Chart0_Step5_sub38 ++ _p_Chart0_Step5_sub39 ++ _p_Chart0_Step5_sub40 ++ _p_Chart0_Step5_sub41 ++ _p_Chart0_Step5_sub42 ++ _p_Chart0_Step5_sub43 ++ _p_Chart0_Step5_sub44 ++ _p_Chart0_Step5_sub45 ++ _p_Chart0_Step5_sub46 ++ _p_Chart0_Step5_sub47 ++ _p_Chart0_Step5_sub48 ++ _p_Chart0_Step5_sub49 ++ _p_Chart0_Step5_sub50 ++ _p_Chart0_Step5_sub51 ++ _p_Chart0_Step5_sub52 ++ _p_Chart0_Step5_sub53 ++ _p_Chart0_Step5_sub54 ++ _p_Chart0_Step5_sub55 ++ _p_Chart0_Step5_sub56 ++ _p_Chart0_Step5_sub57 ++ _p_Chart0_Step5_sub58 ++ _p_Chart0_Step5_sub59 ++ _p_Chart0_Step5_sub60 ++ _p_Chart0_Step5_sub61 ++ _p_Chart0_Step5_sub62 ++ _p_Chart0_Step5_sub63 ++ _p_Chart0_Step5_sub64 ++ _p_Chart0_Step5_sub65 ++ _p_Chart0_Step5_sub66 ++ _p_Chart0_Step5_sub67 ++ _p_Chart0_Step5_sub68 ++ _p_Chart0_Step5_sub69 ++ _p_Chart0_Step5_sub70 ++ _p_Chart0_Step5_sub71 ++ _p_Chart0_Step5_sub72 ++ _p_Chart0_Step5_sub73 ++ _p_Chart0_Step5_sub74 ++ _p_Chart0_Step5_sub75 ++ _p_Chart0_Step5_sub76 ++ _p_Chart0_Step5_sub77 ++ _p_Chart0_Step5_sub78 ++ _p_Chart0_Step5_sub79 ++ _p_Chart0_Step5_sub80 ++ _p_Chart0_Step5_sub81 ++ _p_Chart0_Step5_sub82 ++ _p_Chart0_Step5_sub83 ++ _p_Chart0_Step5_sub84 ++ _p_Chart0_Step5_sub85 ++ _p_Chart0_Step5_sub86 ++ _p_Chart0_Step5_sub87 ++ _p_Chart0_Step5_sub88 ++ _p_Chart0_Step5_sub89 ++ _p_Chart0_Step5_sub90 ++ _p_Chart0_Step5_sub91 ++ _p_Chart0_Step5_sub92 ++ _p_Chart0_Step5_sub93 ++ _p_Chart0_Step5_sub94 ++ _p_Chart0_Step5_sub95 ++ _p_Chart0_Step5_sub96 ++ _p_Chart0_Step5_sub97 ++ _p_Chart0_Step5_sub98 ++ _p_Chart0_Step5_sub99

theorem step5_ok : checkStepChunk bank (deg3Guards 0) stepChunk5 = true := by
  unfold stepChunk5 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
