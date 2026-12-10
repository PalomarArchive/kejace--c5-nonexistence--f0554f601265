import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

private abbrev m0 : List (Nat × Nat) := []
private abbrev m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
private abbrev m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
private abbrev m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
private abbrev m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
private abbrev tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
private abbrev tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

private def sub0 : List BankStep := [
  .comb 2643 [(2154,[tP 1 m0]),(674,[tP 1 (m3 0 3 1 1 2 2),tP 1 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2644 [(2155,[tP 1 m0]),(674,[tN 0 (m3 0 3 1 1 2 2),tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2645 [(1441,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 2 3 3 2),tN 0 (m3 0 2 2 2 3 3)])],
  .comb 2646 [(2433,[tP 1 m0]),(674,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m3 0 2 1 3 2 2),tN 0 (m3 0 2 1 2 2 3),tN 0 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 2647 [(1454,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 4 3 1)])],
  .comb 2648 [(1455,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 4 3 1)])],
  .comb 2649 [(2434,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2650 [(1459,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 2651 [(1460,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2652 [(2438,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2653 [(1769,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 1 2 4 3 2)])],
  .comb 2654 [(2439,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 4 3 1),tP 1 (m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 2655 [(1639,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2656 [(1640,[tP 1 m0]),(674,[tN 0 (m4 0 4 1 1 2 1 3 2),tN 0 (m4 0 3 1 2 2 1 3 2)])],
  .comb 2657 [(1579,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 1 2 4 3 1)])],
  .comb 2658 [(1581,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 2659 [(1478,[tP 1 m0]),(674,[tN 0 (m4 0 3 1 1 2 3 3 2),tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 4 3 2),tN 1 (m4 0 2 1 1 2 3 3 3)])],
  .comb 2660 [(2443,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 2 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2661 [(2444,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2662 [(2446,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 2663 [(2210,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2664 [(2211,[tP 1 m0]),(674,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 2665 [(2449,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2666 [(2000,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 2667 [(2450,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 1 3 2)])],
  .comb 2668 [(1715,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 2 2 3 3 2),tN 1 (m3 0 2 2 2 3 3)])],
  .comb 2669 [(1716,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 2 2 3 2)])],
  .comb 2670 [(1717,[tP 1 m0]),(674,[tP 1 (m3 0 3 2 1 3 2),tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 2671 [(2455,[tP 1 m0]),(674,[tP 1 (m3 0 3 1 2 2 2),tP 2 (m3 0 2 1 3 2 2),tP 1 (m4 0 2 1 3 2 1 3 1)])],
  .comb 2672 [(2456,[tP 1 m0]),(674,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m4 0 3 1 2 2 1 3 1)])],
  .comb 2673 [(2457,[tP 1 m0]),(674,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2674 [(1516,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 3 3 1),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 2675 [(2459,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2676 [(1519,[tP 1 m0]),(674,[tN 0 (m4 0 3 1 1 2 3 3 3),tN 1 (m4 0 2 1 2 2 3 3 3),tN 1 (m4 0 2 1 1 2 4 3 3),tN 1 (m4 0 2 1 1 2 3 3 4)])],
  .comb 2677 [(1787,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 3 3 3),tN 1 (m4 0 1 1 2 2 3 3 3),tN 1 (m4 0 1 1 1 2 4 3 3),tN 1 (m4 0 1 1 1 2 3 3 4)])],
  .comb 2678 [(2462,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 1 (m4 0 1 1 4 2 3 3 1),tN 1 (m4 0 1 1 3 2 4 3 1),tN 1 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 2679 [(1525,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 3 3 2),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 1 2 4 3 2)])],
  .comb 2680 [(1594,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 3 3 1),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1)])],
  .comb 2681 [(1531,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 3 3 2),tP 1 (m4 0 4 1 1 2 2 3 3),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 4 3 2),tP 2 (m4 0 3 1 1 2 3 3 3)])],
  .comb 2682 [(2466,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 2683 [(1658,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 4 1 1 2 1 3 3),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 2 2 1 3 3),tP 1 (m4 0 3 1 1 2 3 3 2),tP 2 (m4 0 3 1 1 2 2 3 3)])],
  .comb 2684 [(2467,[tP 1 m0]),(674,[tP 2 (m4 0 4 1 2 2 2 3 1),tP 2 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2685 [(1660,[tP 1 m0]),(674,[tN 0 (m3 0 4 1 1 2 1),tN 0 (m3 0 3 1 2 2 1)])],
  .comb 2686 [(1791,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 0 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 2687 [(2219,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 2 3 1)])],
  .comb 2688 [(2008,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 1 3 2),tN 1 (m2 0 3 3 3)])],
  .comb 2689 [(680,[tN 0 m0]),(678,[tP 1 m0])],
  .comb 2690 [(702,[tN 0 m0]),(678,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 2691 [(704,[tN 0 m0]),(678,[tP 1 (m2 0 1 2 1)])],
  .comb 2692 [(715,[tN 0 m0]),(678,[tN 0 (m2 0 1 2 2),tP 2 (m3 0 1 2 1 3 1)])],
  .comb 2693 [(721,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 1 3 1),tN 1 (m2 1 2 3 1)])],
  .comb 2694 [(747,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 2695 [(750,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 2 3),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2696 [(1750,[tN 0 m0]),(678,[tP 1 (m2 1 1 2 3),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2697 [(795,[tN 0 m0]),(678,[tP 1 (m2 0 1 2 3),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2698 [(810,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 2699 [(2048,[tN 0 m0]),(678,[tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2700 [(1572,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m2 1 3 2 1)])],
  .comb 2701 [(2147,[tN 0 m0]),(678,[tP 1 (m2 0 1 1 2),tP 1 (m1 1 3)])],
  .comb 2702 [(1771,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 2703 [(1578,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2704 [(1854,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2705 [(1955,[tN 0 m0]),(678,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2706 [(2322,[tN 0 m0]),(678,[tN 0 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 2707 [(2497,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2708 [(2168,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2709 [(2499,[tN 0 m0]),(678,[tN 0 (m2 1 1 3 1)])],
  .comb 2710 [(2106,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 2711 [(1958,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 2712 [(2170,[tN 0 m0]),(678,[tP 1 (m2 0 1 1 1)])],
  .comb 2713 [(2501,[tN 0 m0]),(678,[tP 1 (m2 1 2 2 2),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2714 [(2171,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 2 1),tP 1 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 2715 [(2507,[tN 0 m0]),(678,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2716 [(2508,[tN 0 m0]),(678,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2717 [(2509,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2718 [(2510,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 2719 [(2175,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2720 [(2176,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 1 3 3 1)])],
  .comb 2721 [(2178,[tN 0 m0]),(678,[tN 0 (m2 0 1 1 2)])],
  .comb 2722 [(2179,[tN 0 m0]),(678,[tP 1 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 2723 [(2265,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2724 [(2023,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2725 [(2328,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2726 [(2516,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 2727 [(2331,[tN 0 m0]),(678,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2728 [(2520,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2729 [(2266,[tN 0 m0]),(678,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2730 [(2026,[tN 0 m0]),(678,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 2731 [(2334,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2732 [(2522,[tN 0 m0]),(678,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2733 [(2268,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2734 [(2269,[tN 0 m0]),(678,[tP 1 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 2735 [(2270,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2736 [(2272,[tN 0 m0]),(678,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2737 [(2273,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2738 [(2336,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 2739 [(2526,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 2740 [(2029,[tN 0 m0]),(678,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2741 [(2338,[tN 0 m0]),(678,[tP 1 (m2 1 2 3 1)])],
  .comb 2742 [(2528,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 2743 [(2033,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2744 [(2188,[tN 0 m0]),(678,[tN 0 (m2 0 1 2 2)])],
  .comb 2745 [(2129,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2746 [(1979,[tN 0 m0]),(678,[tN 0 (m3 0 2 2 1 3 1),tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 2747 [(2349,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2748 [(2350,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2749 [(1947,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2750 [(2046,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 2751 [(1982,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2752 [(2141,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 2753 [(2542,[tN 0 m0]),(678,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2754 [(2544,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 2755 [(2545,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2756 [(2149,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m2 1 3 3 1)])],
  .comb 2757 [(2150,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2758 [(2151,[tN 0 m0]),(678,[tP 1 (m2 0 1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 2759 [(1995,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 3 1),tN 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 1 3 3 1)])],
  .comb 2760 [(1996,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2761 [(2158,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 2762 [(2159,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 2763 [(2549,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2764 [(2550,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2765 [(2551,[tN 0 m0]),(678,[tN 1 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 2766 [(2552,[tN 0 m0]),(678,[tP 2 (m3 0 2 2 1 3 1),tN 0 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 2767 [(2352,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2768 [(2003,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m2 1 3 3 1),tN 1 (m3 1 2 2 1 3 1)])],
  .comb 2769 [(2004,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2770 [(2169,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 2771 [(2556,[tN 0 m0]),(678,[tN 1 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2772 [(2557,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2773 [(2358,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 3 2 2),tN 0 (m3 0 1 1 2 2 3),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2774 [(2563,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 2 3),tP 1 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 2775 [(1136,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2),tP 1 (m3 1 2 2 1 3 3)])],
  .comb 2776 [(2365,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2777 [(2261,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1),tN 0 (m2 1 3 3 2)])],
  .comb 2778 [(1163,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 2779 [(2568,[tN 0 m0]),(678,[tP 1 (m3 0 3 1 1 2 2),tP 1 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2780 [(2018,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2781 [(1604,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m2 1 3 2 2),tP 1 (m2 1 2 2 3)])],
  .comb 2782 [(2223,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 1 2 2),tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 2783 [(2572,[tN 0 m0]),(678,[tP 1 (m2 0 3 2 2),tP 1 (m3 0 2 1 1 2 2),tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2784 [(2117,[tN 0 m0]),(678,[tP 1 (m3 0 1 1 2 2 1),tN 0 (m2 1 3 2 1)])],
  .comb 2785 [(2573,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2786 [(2575,[tN 0 m0]),(678,[tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 2787 [(2225,[tN 0 m0]),(678,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2788 [(2576,[tN 0 m0]),(678,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2789 [(2181,[tN 0 m0]),(678,[tN 0 (m2 0 2 2 2)])],
  .comb 2790 [(1963,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 2791 [(2377,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2792 [(2581,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2793 [(2584,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2794 [(1738,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 2795 [(1739,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 2796 [(1740,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2797 [(2267,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 1 3 3)])],
  .comb 2798 [(2027,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 2799 [(2380,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 3 2 1)])],
  .comb 2800 [(2271,[tN 0 m0]),(678,[tN 0 (m2 2 1 3 3)])],
  .comb 2801 [(2028,[tN 0 m0]),(678,[tP 1 (m2 2 3 3 2)])],
  .comb 2802 [(2384,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 2803 [(2274,[tN 0 m0]),(678,[tP 1 (m2 1 1 3 3)])],
  .comb 2804 [(2275,[tN 0 m0]),(678,[tN 0 (m1 3 3)])],
  .comb 2805 [(2276,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2806 [(2277,[tN 0 m0]),(678,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 2807 [(2278,[tN 0 m0]),(678,[tN 0 (m2 1 1 3 2)])],
  .comb 2808 [(2030,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 2 3 2)])],
  .comb 2809 [(2592,[tN 0 m0]),(678,[tP 1 (m2 0 3 1 1)])],
  .comb 2810 [(2034,[tN 0 m0]),(678,[tP 1 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 2811 [(2035,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 3 3 1)])],
  .comb 2812 [(2128,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2813 [(1939,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2814 [(2132,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 3 2 1),tN 0 (m3 0 1 1 4 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 2815 [(1812,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m3 0 1 1 2 3 3)])],
  .comb 2816 [(1975,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 1 3 3 2),tP 2 (m4 0 1 1 2 2 1 3 2)])],
  .comb 2817 [(1745,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2818 [(2599,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 2819 [(1294,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 2820 [(2391,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 1 2 4 3 1),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2821 [(1298,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 2822 [(2602,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 2823 [(2393,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 2824 [(2604,[tN 0 m0]),(678,[tP 1 (m3 1 2 2 3 3 1),tP 1 (m3 1 2 2 2 3 2)])],
  .comb 2825 [(1306,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2826 [(1686,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 2827 [(2606,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2828 [(2397,[tN 0 m0]),(678,[tP 1 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 2829 [(2609,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2830 [(1317,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 3 3 1),tP 1 (m3 0 1 1 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 2831 [(1560,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 3 2 1),tN 0 (m3 0 1 1 4 2 1)])],
  .comb 2832 [(2242,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])],
  .comb 2833 [(2243,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1)])],
  .comb 2834 [(1334,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 2835 [(2407,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2)])],
  .comb 2836 [(1342,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1)])],
  .comb 2837 [(2617,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 2)])],
  .comb 2838 [(2416,[tN 0 m0]),(678,[tN 0 (m3 1 2 2 4 3 1),tN 0 (m3 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 2839 [(2623,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2840 [(1371,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2841 [(2626,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2842 [(1566,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 2843 [(2246,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 2844 [(2627,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2845 [(1383,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 2846 [(1570,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 3 2 2),tP 1 (m3 0 1 1 4 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 2847 [(2247,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m3 0 1 1 3 2 2)])],
  .comb 2848 [(1394,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 2 3 2),tN 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 2849 [(2424,[tN 0 m0]),(678,[tN 1 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2850 [(1398,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 2851 [(2633,[tN 0 m0]),(678,[tP 2 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 2)])],
  .comb 2852 [(2426,[tN 0 m0]),(678,[tN 1 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 4 3 1),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2853 [(2638,[tN 0 m0]),(678,[tP 2 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2854 [(1634,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3),tN 0 (m4 0 1 1 3 2 1 3 2),tN 1 (m3 0 1 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 2855 [(2427,[tN 0 m0]),(678,[tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2856 [(2250,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m3 0 2 1 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 1),tN 1 (m3 0 1 1 3 3 2)])],
  .comb 2857 [(1697,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 2),tP 2 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2858 [(2639,[tN 0 m0]),(678,[tN 1 (m3 0 3 2 3 3 1),tN 0 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 2859 [(2640,[tN 0 m0]),(678,[tN 1 (m3 0 2 2 3 3 1),tN 0 (m3 0 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2860 [(2292,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 1 (m3 1 2 2 1 3 3)])],
  .comb 2861 [(2058,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 2 (m3 1 2 2 2 3 2)])],
  .comb 2862 [(2431,[tN 0 m0]),(678,[tP 2 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 2863 [(2643,[tN 0 m0]),(678,[tP 2 (m3 0 3 1 1 2 2),tP 1 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2864 [(2294,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2)])],
  .comb 2865 [(2644,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2866 [(1436,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 2867 [(2646,[tN 0 m0]),(678,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m3 0 2 1 3 2 2),tN 0 (m3 0 2 1 2 2 3),tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2868 [(1452,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 1 1 3 2 3 3 1)])],
  .comb 2869 [(1453,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 3 3 1)])],
  .comb 2870 [(2649,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 2871 [(1457,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 1 1 4 2 1 3 2)])],
  .comb 2872 [(1458,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 1 1 4 2 2 3 2)])],
  .comb 2873 [(2652,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2874 [(2654,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 4 3 1),tP 1 (m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 2875 [(1703,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2876 [(1638,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 2)])],
  .comb 2877 [(1580,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1)])],
  .comb 2878 [(1476,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 3 3 2),tP 2 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 2879 [(1477,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2880 [(1643,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2),tN 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 2881 [(2660,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 3 2 2 3 2)])],
  .comb 2882 [(1644,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 2883 [(2661,[tN 0 m0]),(678,[tP 2 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2884 [(1777,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 3 3 2),tP 2 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 1 3 2 1 3 3),tN 0 (m3 1 2 2 3 3 2),tN 1 (m3 1 2 2 2 3 3)])],
  .comb 2885 [(2662,[tN 0 m0]),(678,[tN 0 (m3 1 2 2 1 3 2)])],
  .comb 2886 [(2104,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 2887 [(2665,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2888 [(2667,[tN 0 m0]),(678,[tN 0 (m3 0 2 2 1 3 2),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2889 [(2296,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2890 [(2297,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 2891 [(1784,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 1 2 2 3 3 2),tN 1 (m3 1 2 2 2 3 3)])],
  .comb 2892 [(1785,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 2893 [(2671,[tN 0 m0]),(678,[tP 1 (m3 0 2 1 3 2 2),tP 1 (m4 0 2 1 3 2 1 3 1)])],
  .comb 2894 [(2672,[tN 0 m0]),(678,[tN 1 (m3 0 3 1 2 2 2),tN 0 (m4 0 3 1 2 2 1 3 1),tN 0 (m3 0 2 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 2895 [(1786,[tN 0 m0]),(678,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2)])],
  .comb 2896 [(2673,[tN 0 m0]),(678,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2897 [(1515,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1)])],
  .comb 2898 [(2675,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 2899 [(1523,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 1 1 4 2 3 3 2),tN 0 (m4 0 1 1 3 2 4 3 2)])],
  .comb 2900 [(2678,[tN 0 m0]),(678,[tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2901 [(1593,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1)])],
  .comb 2902 [(1718,[tN 0 m0]),(678,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tP 2 (m4 0 1 1 2 2 3 3 3),tP 2 (m4 0 1 1 2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 2903 [(2682,[tN 0 m0]),(678,[tP 2 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 3 3 2),tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2904 [(1657,[tN 0 m0]),(678,[tN 0 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 3 2 3 3 2),tN 1 (m4 0 1 1 3 2 2 3 3)])],
  .comb 2905 [(2684,[tN 0 m0]),(678,[tP 2 (m4 0 4 1 2 2 2 3 1),tP 2 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2906 [(2300,[tN 0 m0]),(678,[tN 0 (m2 2 3 3 3),tN 1 (m2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 2907 [(2111,[tN 0 m0]),(678,[tN 0 (m3 1 1 2 4 3 1)])],
  .comb 2908 [(690,[tN 0 m0]),(688,[tP 1 m0])],
  .comb 2909 [(706,[tN 0 m0]),(688,[tN 0 (m1 2 2)])],
  .comb 2910 [(711,[tN 0 m0]),(688,[tP 1 (m2 1 2 2 1),tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 2911 [(716,[tN 0 m0]),(688,[tN 0 (m1 1 3),tP 2 (m2 1 2 2 1)])],
  .comb 2912 [(723,[tN 0 m0]),(688,[tN 0 (m2 1 1 2 2),tN 1 (m1 2 3)])],
  .comb 2913 [(732,[tN 0 m0]),(688,[tN 1 (m1 1 3),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 2914 [(753,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 2915 [(756,[tN 0 m0]),(688,[tP 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2916 [(1627,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2917 [(1883,[tN 0 m0]),(688,[tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1)])],
  .comb 2918 [(840,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 2919 [(843,[tN 0 m0]),(688,[tN 0 (m2 0 1 1 3),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 2920 [(2312,[tN 0 m0]),(688,[tP 1 (m2 2 1 3 1)])],
  .comb 2921 [(2208,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2922 [(1705,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 2923 [(1641,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2924 [(2493,[tN 0 m0]),(688,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2925 [(1919,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2926 [(1888,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 2927 [(2002,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2928 [(2214,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2929 [(2215,[tN 0 m0]),(688,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2930 [(2257,[tN 0 m0]),(688,[tP 1 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 2931 [(2218,[tN 0 m0]),(688,[tP 1 (m2 0 1 2 1)])],
  .comb 2932 [(2113,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2),tN 0 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 2933 [(2221,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2)])],
  .comb 2934 [(2511,[tN 0 m0]),(688,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 2935 [(2513,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2936 [(2325,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2937 [(2182,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2938 [(2226,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 2939 [(2517,[tN 0 m0]),(688,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2940 [(2183,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2941 [(2227,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2942 [(2332,[tN 0 m0]),(688,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 2943 [(2228,[tN 0 m0]),(688,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2944 [(2523,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2945 [(2524,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2946 [(2186,[tN 0 m0]),(688,[tN 0 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 2947 [(2339,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2948 [(2192,[tN 0 m0]),(688,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2949 [(2237,[tN 0 m0]),(688,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 2950 [(2239,[tN 0 m0]),(688,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 2951 [(2240,[tN 0 m0]),(688,[tN 0 (m2 0 2 1 1)])],
  .comb 2952 [(2531,[tN 0 m0]),(688,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2953 [(2345,[tN 0 m0]),(688,[tP 1 (m3 1 2 2 2 3 2)])],
  .comb 2954 [(2536,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 2955 [(2537,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2956 [(2346,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2957 [(2205,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 2958 [(2546,[tN 0 m0]),(688,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 2959 [(2547,[tN 0 m0]),(688,[tP 1 (m3 1 2 2 1 3 1),tN 1 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2960 [(2103,[tN 0 m0]),(688,[tN 0 (m3 0 2 1 1 2 1),tN 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2961 [(2351,[tN 0 m0]),(688,[tP 2 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2962 [(2555,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 1 3 1),tN 1 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 2963 [(2216,[tN 0 m0]),(688,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 2964 [(2354,[tN 0 m0]),(688,[tN 0 (m3 1 1 2 1 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 2965 [(2558,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 2 3 3 2),tN 0 (m3 0 1 2 2 3 3)])],
  .comb 2966 [(2355,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 2967 [(1098,[tN 0 m0]),(688,[tP 1 (m3 0 3 1 2 3 1),tP 1 (m3 0 2 1 3 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2968 [(2560,[tN 0 m0]),(688,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m2 2 3 3 2),tN 0 (m2 2 2 3 3)])],
  .comb 2969 [(2561,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 0 1 2 1 3 3)])],
  .comb 2970 [(2361,[tN 0 m0]),(688,[tN 0 (m2 1 3 3 1),tN 0 (m3 1 2 2 1 3 1),tN 0 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 2971 [(2565,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2972 [(2362,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2973 [(2301,[tN 0 m0]),(688,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2974 [(1666,[tN 0 m0]),(688,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 2975 [(2077,[tN 0 m0]),(688,[tP 1 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2976 [(1213,[tN 0 m0]),(688,[tP 1 (m2 0 3 2 2),tP 1 (m3 0 2 1 1 2 2),tP 1 (m2 0 2 2 3)])],
  .comb 2977 [(1219,[tN 0 m0]),(688,[tN 1 (m3 0 3 1 1 2 1),tN 1 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 2978 [(2367,[tN 0 m0]),(688,[tP 2 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 3 3),tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 2979 [(2369,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2980 [(2574,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2981 [(2371,[tN 0 m0]),(688,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2982 [(2373,[tN 0 m0]),(688,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 2983 [(2577,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2984 [(2578,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2985 [(2579,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2986 [(2375,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 2987 [(2583,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2988 [(1676,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2989 [(1613,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2990 [(2379,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 2991 [(2184,[tN 0 m0]),(688,[tN 0 (m3 0 3 2 2 3 1)])],
  .comb 2992 [(2229,[tN 0 m0]),(688,[tP 1 (m3 0 3 1 1 3 1)])],
  .comb 2993 [(2586,[tN 0 m0]),(688,[tN 0 (m2 2 1 3 3)])],
  .comb 2994 [(2381,[tN 0 m0]),(688,[tP 1 (m2 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 2995 [(2185,[tN 0 m0]),(688,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2996 [(2230,[tN 0 m0]),(688,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 2997 [(2232,[tN 0 m0]),(688,[tP 1 (m2 0 3 3 1)])],
  .comb 2998 [(2589,[tN 0 m0]),(688,[tN 0 (m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 2999 [(2590,[tN 0 m0]),(688,[tP 1 (m2 2 1 3 2)])],
  .comb 3000 [(2187,[tN 0 m0]),(688,[tN 0 (m3 0 3 2 1 3 1)])],
  .comb 3001 [(2385,[tN 0 m0]),(688,[tP 1 (m2 1 2 3 2)])],
  .comb 3002 [(2189,[tN 0 m0]),(688,[tP 1 (m2 0 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 3003 [(2234,[tN 0 m0]),(688,[tP 1 (m2 0 3 1 1)])],
  .comb 3004 [(2236,[tN 0 m0]),(688,[tP 1 (m2 0 3 2 1)])],
  .comb 3005 [(2387,[tN 0 m0]),(688,[tN 0 (m3 1 1 2 2 3 3),tN 0 (m3 1 1 2 1 3 4)])],
  .comb 3006 [(2595,[tN 0 m0]),(688,[tN 1 (m3 1 2 2 3 3 1),tN 1 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 3007 [(2092,[tN 0 m0]),(688,[tP 1 (m3 0 2 1 1 2 3),tP 2 (m3 0 1 1 2 2 3),tP 2 (m3 0 1 1 1 2 4)])],
  .comb 3008 [(2597,[tN 0 m0]),(688,[tP 1 (m3 1 2 2 1 3 3),tP 1 (m3 1 1 2 2 3 3)])],
  .comb 3009 [(2598,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3010 [(2389,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 3011 [(2600,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 3012 [(1301,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3013 [(2603,[tN 0 m0]),(688,[tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 3014 [(1748,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 3015 [(1689,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 3016 [(2282,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3017 [(2610,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3018 [(2399,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 3019 [(1328,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3020 [(1749,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3021 [(2400,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3022 [(2138,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 3023 [(2613,[tN 0 m0]),(688,[tN 1 (m4 0 1 1 2 2 3 3 2),tN 1 (m4 0 1 1 1 2 4 3 2),tN 0 (m4 0 1 1 1 2 3 3 3)])],
  .comb 3024 [(2402,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4)])],
  .comb 3025 [(2404,[tN 0 m0]),(688,[tP 2 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3026 [(1347,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 2 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 3027 [(1348,[tN 0 m0]),(688,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 3028 [(1349,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 3 2 1 3 1),tP 2 (m4 0 2 1 4 2 1 3 1),tP 2 (m4 0 2 1 3 2 2 3 1)])],
  .comb 3029 [(2408,[tN 0 m0]),(688,[tP 1 (m3 1 2 2 2 3 3),tP 1 (m3 1 2 2 1 3 4)])],
  .comb 3030 [(2409,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 3031 [(2618,[tN 0 m0]),(688,[tN 1 (m3 1 2 2 3 3 2),tN 1 (m3 1 1 2 4 3 2),tN 0 (m3 1 1 2 3 3 3)])],
  .comb 3032 [(2411,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3033 [(2412,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 3034 [(2413,[tN 0 m0]),(688,[tN 1 (m3 1 4 2 1 3 2),tN 1 (m3 1 3 2 2 3 2),tN 0 (m3 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 3035 [(2620,[tN 0 m0]),(688,[tN 1 (m4 0 1 1 2 2 2 3 2),tN 1 (m4 0 1 1 1 2 3 3 2),tN 0 (m4 0 1 1 1 2 2 3 3)])],
  .comb 3036 [(2624,[tN 0 m0]),(688,[tP 2 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 1 2 4 3 1),tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 3037 [(2417,[tN 0 m0]),(688,[tN 1 (m4 0 1 1 4 2 1 3 1),tN 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3038 [(2625,[tN 0 m0]),(688,[tN 1 (m4 0 1 1 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 3039 [(1761,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3040 [(1762,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 2 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 1 2 4 3 1)])],
  .comb 3041 [(1763,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tN 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3042 [(1695,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 2 2 1 3 1),tP 2 (m4 0 2 1 3 2 1 3 1),tP 2 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk5 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step5_ok : checkStepChunk bank (deg3Guards 1) stepChunk5 = true := by
  unfold stepChunk5 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
