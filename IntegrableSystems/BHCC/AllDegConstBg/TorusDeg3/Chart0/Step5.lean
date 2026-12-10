import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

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
  .comb 2604 [(2416,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2605 [(2418,[tN 0 m0]),(639,[tP 1 (m2 1 2 3 2)])],
  .comb 2606 [(2085,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2607 [(2419,[tN 0 m0]),(639,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 2608 [(2050,[tN 0 m0]),(639,[tN 0 (m2 0 2 2 2)])],
  .comb 2609 [(1904,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2610 [(2254,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2611 [(2423,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 2612 [(2426,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2613 [(1681,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2614 [(1682,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 2615 [(1683,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 2616 [(2128,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 1 3 3)])],
  .comb 2617 [(1945,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 3 3 2)])],
  .comb 2618 [(2257,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 3 2 1)])],
  .comb 2619 [(2131,[tN 0 m0]),(639,[tN 0 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 2620 [(1946,[tN 0 m0]),(639,[tP 1 (m2 2 3 3 2)])],
  .comb 2621 [(2261,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 2622 [(2132,[tN 0 m0]),(639,[tP 1 (m2 1 1 3 3)])],
  .comb 2623 [(2133,[tN 0 m0]),(639,[tN 0 (m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 2624 [(2134,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2625 [(2135,[tN 0 m0]),(639,[tN 0 (m2 2 1 3 2)])],
  .comb 2626 [(2136,[tN 0 m0]),(639,[tN 0 (m2 1 1 3 2)])],
  .comb 2627 [(1948,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 2628 [(2434,[tN 0 m0]),(639,[tP 1 (m2 0 3 1 1)])],
  .comb 2629 [(1952,[tN 0 m0]),(639,[tP 1 (m2 2 2 3 2)])],
  .comb 2630 [(1953,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 3 3 1)])],
  .comb 2631 [(2017,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 2632 [(1881,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2633 [(2021,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 3 2 1),tN 0 (m3 0 1 1 4 2 1)])],
  .comb 2634 [(1754,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m3 0 1 1 2 3 3)])],
  .comb 2635 [(1915,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 1 3 3 2),tP 2 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 2636 [(1688,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2637 [(2441,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2638 [(1230,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 2639 [(2268,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 4 3 1),tN 0 (m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 2640 [(1234,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 2641 [(2444,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2642 [(2270,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 2643 [(2446,[tN 0 m0]),(639,[tP 1 (m3 1 2 2 3 3 1),tP 1 (m3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 2644 [(1242,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2645 [(1624,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 2646 [(2448,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2647 [(2274,[tN 0 m0]),(639,[tP 1 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 2648 [(2451,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2649 [(1253,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 3 3 1),tP 1 (m3 0 1 1 4 3 1)])],
  .comb 2650 [(1498,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 3 2 1),tN 0 (m3 0 1 1 4 2 1)])],
  .comb 2651 [(2100,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 2652 [(2101,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1)])],
  .comb 2653 [(1270,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2654 [(2284,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2)])],
  .comb 2655 [(1278,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 2656 [(2459,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 2)])],
  .comb 2657 [(2293,[tN 0 m0]),(639,[tN 0 (m3 1 2 2 4 3 1),tN 0 (m3 1 2 2 3 3 2)])],
  .comb 2658 [(2465,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2659 [(1307,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 2660 [(2468,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2661 [(1504,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 2662 [(2104,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 2663 [(2469,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 2664 [(1319,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 2665 [(1507,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 3 2 2),tP 1 (m3 0 1 1 4 2 2)])],
  .comb 2666 [(2105,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m3 0 1 1 3 2 2)])],
  .comb 2667 [(1330,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 2 3 2),tN 1 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 2668 [(2301,[tN 0 m0]),(639,[tN 1 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2669 [(1334,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2670 [(2475,[tN 0 m0]),(639,[tP 2 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 2)])],
  .comb 2671 [(2303,[tN 0 m0]),(639,[tN 1 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 4 3 1),tN 0 (m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 2672 [(2480,[tN 0 m0]),(639,[tP 2 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2673 [(1573,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3),tN 0 (m4 0 1 1 3 2 1 3 2),tN 1 (m3 0 1 1 3 3 3)])],
  .comb 2674 [(2304,[tN 0 m0]),(639,[tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2675 [(2110,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m3 0 2 1 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 1),tN 1 (m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 2676 [(1637,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 2),tP 2 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2677 [(2481,[tN 0 m0]),(639,[tN 1 (m3 0 3 2 3 3 1),tN 0 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2678 [(2482,[tN 0 m0]),(639,[tN 1 (m3 0 2 2 3 3 1),tN 0 (m3 0 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2679 [(2149,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 1 (m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 2680 [(1967,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 2 (m3 1 2 2 2 3 2)])],
  .comb 2681 [(2308,[tN 0 m0]),(639,[tP 2 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2682 [(2485,[tN 0 m0]),(639,[tP 2 (m3 0 3 1 1 2 2),tP 1 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2683 [(2151,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 2684 [(2486,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2685 [(1372,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 2686 [(2488,[tN 0 m0]),(639,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m3 0 2 1 3 2 2),tN 0 (m3 0 2 1 2 2 3),tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2687 [(1388,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 1 1 3 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 2688 [(1389,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 3 3 1)])],
  .comb 2689 [(2491,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2690 [(1393,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 1 1 4 2 1 3 2)])],
  .comb 2691 [(1394,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 1 1 4 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 2692 [(2494,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2693 [(2496,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 4 3 1),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2694 [(1643,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2695 [(1577,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 2696 [(1517,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1)])],
  .comb 2697 [(1412,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 3 3 2),tP 2 (m4 0 1 1 3 2 2 3 3)])],
  .comb 2698 [(1413,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2699 [(1582,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2),tN 1 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 2700 [(2502,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 3 2 2 3 2)])],
  .comb 2701 [(1583,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2702 [(2503,[tN 0 m0]),(639,[tP 2 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2703 [(2504,[tN 0 m0]),(639,[tN 1 (m3 0 3 1 2 2 1),tP 2 (m3 0 3 1 2 3 1),tN 1 (m3 0 2 1 3 2 1),tP 2 (m3 0 2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 2704 [(2505,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 3 2 2),tN 0 (m4 0 1 1 3 2 1 3 1),tP 1 (m3 0 1 1 2 2 3),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2705 [(2506,[tN 0 m0]),(639,[tN 0 (m3 1 2 2 1 3 2)])],
  .comb 2706 [(1998,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 2707 [(2509,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 2708 [(2511,[tN 0 m0]),(639,[tN 0 (m3 0 2 2 1 3 2),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2709 [(2155,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2710 [(2156,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2711 [(1727,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 1 2 2 3 3 2),tN 1 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 2712 [(1728,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 2713 [(2515,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 3 2 2),tP 1 (m4 0 2 1 3 2 1 3 1)])],
  .comb 2714 [(2516,[tN 0 m0]),(639,[tN 1 (m3 0 3 1 2 2 2),tN 0 (m4 0 3 1 2 2 1 3 1),tN 0 (m3 0 2 1 3 2 2)])],
  .comb 2715 [(1729,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 2716 [(2517,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2717 [(1453,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1)])],
  .comb 2718 [(2519,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2719 [(1461,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 1 1 4 2 3 3 2),tN 0 (m4 0 1 1 3 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 2720 [(2522,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2721 [(1532,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 1)])],
  .comb 2722 [(1659,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tP 2 (m4 0 1 1 2 2 3 3 3),tP 2 (m4 0 1 1 2 2 2 3 4)])],
  .comb 2723 [(2526,[tN 0 m0]),(639,[tP 2 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 3 3 2),tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 2724 [(1597,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 3 2 3 3 2),tN 1 (m4 0 1 1 3 2 2 3 3)])],
  .comb 2725 [(2528,[tN 0 m0]),(639,[tP 2 (m4 0 4 1 2 2 2 3 1),tP 2 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2726 [(2160,[tN 0 m0]),(639,[tN 0 (m2 2 3 3 3),tN 1 (m2 2 2 3 4)])],
  .comb 2727 [(2005,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 2728 [(651,[tN 0 m0]),(649,[tP 1 m0])],
  .comb 2729 [(669,[tN 0 m0]),(649,[tN 0 (m1 2 2)])],
  .comb 2730 [(713,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])],
  .comb 2731 [(716,[tN 0 m0]),(649,[tP 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 2732 [(743,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m2 2 3 3 1)])],
  .comb 2733 [(1630,[tN 0 m0]),(649,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2734 [(803,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 2735 [(806,[tN 0 m0]),(649,[tN 0 (m2 0 1 1 3),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 2736 [(2174,[tN 0 m0]),(649,[tP 1 (m2 2 1 3 1)])],
  .comb 2737 [(2111,[tN 0 m0]),(649,[tN 0 (m2 0 1 1 1)])],
  .comb 2738 [(1645,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2739 [(1580,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 2740 [(2179,[tN 0 m0]),(649,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2741 [(1858,[tN 0 m0]),(649,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2742 [(1767,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2743 [(1932,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 2744 [(2077,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2745 [(2118,[tN 0 m0]),(649,[tP 1 (m3 0 1 1 2 2 2)])],
  .comb 2746 [(2079,[tN 0 m0]),(649,[tP 1 (m2 0 1 2 1)])],
  .comb 2747 [(2081,[tN 0 m0]),(649,[tN 0 (m2 0 2 1 1),tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 2748 [(2189,[tN 0 m0]),(649,[tP 1 (m2 2 1 3 2),tN 0 (m1 3 3)])],
  .comb 2749 [(2375,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2750 [(2376,[tN 0 m0]),(649,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2751 [(2190,[tN 0 m0]),(649,[tN 0 (m2 1 2 3 2),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 2752 [(908,[tN 0 m0]),(649,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m2 0 2 2 2)])],
  .comb 2753 [(2378,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2754 [(2194,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2755 [(2051,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 2756 [(2086,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2757 [(2382,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2758 [(2198,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2759 [(2052,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 2760 [(2087,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2761 [(2202,[tN 0 m0]),(649,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 2762 [(2088,[tN 0 m0]),(649,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2763 [(2388,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 2764 [(2389,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2765 [(2054,[tN 0 m0]),(649,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 2766 [(2210,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2767 [(2211,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 2768 [(2096,[tN 0 m0]),(649,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 2769 [(2098,[tN 0 m0]),(649,[tN 0 (m2 0 2 2 1)])],
  .comb 2770 [(2397,[tN 0 m0]),(649,[tP 1 (m2 1 2 3 2)])],
  .comb 2771 [(2398,[tN 0 m0]),(649,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 2772 [(2217,[tN 0 m0]),(649,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2773 [(2070,[tN 0 m0]),(649,[tN 0 (m3 0 2 1 2 2 2)])],
  .comb 2774 [(2109,[tN 0 m0]),(649,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 2775 [(2220,[tN 0 m0]),(649,[tP 1 (m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 2776 [(2116,[tN 0 m0]),(649,[tP 1 (m2 0 3 2 1)])],
  .comb 2777 [(2404,[tN 0 m0]),(649,[tP 1 (m3 1 2 2 1 3 1),tP 2 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2778 [(2406,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 2 3 3 2),tN 0 (m3 0 1 2 2 3 3)])],
  .comb 2779 [(2227,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 2780 [(1040,[tN 0 m0]),(649,[tP 1 (m3 0 3 1 2 3 1),tP 1 (m3 0 2 1 3 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2781 [(2408,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m2 2 3 3 2),tN 0 (m2 2 2 3 3)])],
  .comb 2782 [(2231,[tN 0 m0]),(649,[tN 0 (m2 1 3 3 2),tN 0 (m3 1 2 2 1 3 2),tN 0 (m2 1 2 3 3)])],
  .comb 2783 [(2233,[tN 0 m0]),(649,[tP 1 (m2 1 2 3 2),tP 1 (m3 1 1 2 1 3 2),tP 1 (m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 2784 [(1740,[tN 0 m0]),(649,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2785 [(2412,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2786 [(2235,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2787 [(1667,[tN 0 m0]),(649,[tN 0 (m3 0 3 1 1 3 1),tN 0 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 2788 [(2161,[tN 0 m0]),(649,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2789 [(1976,[tN 0 m0]),(649,[tP 1 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2790 [(1145,[tN 0 m0]),(649,[tP 1 (m2 0 3 1 2),tP 1 (m2 0 2 1 3),tP 1 (m3 0 2 1 2 2 1)])],
  .comb 2791 [(2242,[tN 0 m0]),(649,[tP 2 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 3 3),tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 2792 [(1155,[tN 0 m0]),(649,[tN 0 (m2 0 3 2 2),tN 1 (m3 0 2 1 1 2 2),tN 1 (m2 0 2 2 3)])],
  .comb 2793 [(2244,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2794 [(2417,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2795 [(2246,[tN 0 m0]),(649,[tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 2796 [(2248,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2797 [(2249,[tN 0 m0]),(649,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2798 [(2420,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2799 [(2421,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 2800 [(2251,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2801 [(2252,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2802 [(2425,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2803 [(1614,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 2804 [(1552,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2805 [(2256,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 2 3 3)])],
  .comb 2806 [(2089,[tN 0 m0]),(649,[tP 1 (m3 0 3 1 1 3 1)])],
  .comb 2807 [(2428,[tN 0 m0]),(649,[tN 0 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 2808 [(2258,[tN 0 m0]),(649,[tP 1 (m2 1 2 3 3)])],
  .comb 2809 [(2053,[tN 0 m0]),(649,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2810 [(2090,[tN 0 m0]),(649,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 2811 [(2091,[tN 0 m0]),(649,[tP 1 (m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 2812 [(2431,[tN 0 m0]),(649,[tN 0 (m1 3 3)])],
  .comb 2813 [(2432,[tN 0 m0]),(649,[tP 1 (m2 2 1 3 2)])],
  .comb 2814 [(2055,[tN 0 m0]),(649,[tN 0 (m3 0 3 2 1 3 1)])],
  .comb 2815 [(2262,[tN 0 m0]),(649,[tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 2816 [(2057,[tN 0 m0]),(649,[tP 1 (m2 0 3 2 2)])],
  .comb 2817 [(2093,[tN 0 m0]),(649,[tP 1 (m2 0 3 1 1)])],
  .comb 2818 [(2095,[tN 0 m0]),(649,[tP 1 (m2 0 3 2 1)])],
  .comb 2819 [(2264,[tN 0 m0]),(649,[tN 0 (m3 1 1 2 2 3 3),tN 0 (m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 2820 [(2437,[tN 0 m0]),(649,[tN 1 (m3 1 2 2 3 3 1),tN 1 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 2821 [(1989,[tN 0 m0]),(649,[tP 1 (m3 0 2 1 1 2 3),tP 2 (m3 0 1 1 2 2 3),tP 2 (m3 0 1 1 1 2 4)])],
  .comb 2822 [(2439,[tN 0 m0]),(649,[tP 1 (m3 1 2 2 1 3 3),tP 1 (m3 1 1 2 2 3 3)])],
  .comb 2823 [(2440,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 2824 [(2266,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 2825 [(2442,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2826 [(1237,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2827 [(2445,[tN 0 m0]),(649,[tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 2828 [(1691,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2829 [(1627,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 2830 [(2140,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2831 [(2452,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 2832 [(2276,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 2833 [(1264,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2834 [(1692,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2835 [(2277,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 2836 [(2025,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2837 [(2455,[tN 0 m0]),(649,[tN 1 (m4 0 1 1 2 2 3 3 2),tN 1 (m4 0 1 1 1 2 4 3 2),tN 0 (m4 0 1 1 1 2 3 3 3)])],
  .comb 2838 [(2279,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4)])],
  .comb 2839 [(2281,[tN 0 m0]),(649,[tP 2 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 2840 [(1283,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 2 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 1 2 4 3 1)])],
  .comb 2841 [(1284,[tN 0 m0]),(649,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 2842 [(1285,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 3 2 1 3 1),tP 2 (m4 0 2 1 4 2 1 3 1),tP 2 (m4 0 2 1 3 2 2 3 1)])],
  .comb 2843 [(2285,[tN 0 m0]),(649,[tP 1 (m3 1 2 2 2 3 3),tP 1 (m3 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 2844 [(2286,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m4 0 1 1 1 2 1 3 4)])],
  .comb 2845 [(2460,[tN 0 m0]),(649,[tN 1 (m3 1 2 2 3 3 2),tN 1 (m3 1 1 2 4 3 2),tN 0 (m3 1 1 2 3 3 3)])],
  .comb 2846 [(2288,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 2847 [(2289,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 2848 [(2290,[tN 0 m0]),(649,[tN 1 (m3 1 4 2 1 3 2),tN 1 (m3 1 3 2 2 3 2),tN 0 (m3 1 3 2 1 3 3)])],
  .comb 2849 [(2462,[tN 0 m0]),(649,[tN 1 (m4 0 1 1 2 2 2 3 2),tN 1 (m4 0 1 1 1 2 3 3 2),tN 0 (m4 0 1 1 1 2 2 3 3)])],
  .comb 2850 [(2466,[tN 0 m0]),(649,[tP 2 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 1 2 4 3 1),tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2851 [(2294,[tN 0 m0]),(649,[tN 1 (m4 0 1 1 4 2 1 3 1),tN 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 2852 [(2467,[tN 0 m0]),(649,[tN 1 (m4 0 1 1 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2853 [(1704,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2854 [(1705,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 2 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 1 2 4 3 1)])],
  .comb 2855 [(1706,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tN 1 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 2856 [(1635,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 2 2 1 3 1),tP 2 (m4 0 2 1 3 2 1 3 1),tP 2 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2857 [(2146,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 1 (m4 0 1 1 3 2 1 3 1),tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2858 [(1570,[tN 0 m0]),(649,[tN 0 (m4 0 4 1 1 2 1 3 1),tN 0 (m4 0 3 1 2 2 1 3 1)])],
  .comb 2859 [(2029,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 2860 [(1327,[tN 0 m0]),(649,[tP 1 (m3 0 3 1 1 2 3),tP 2 (m3 0 2 1 2 2 3),tP 2 (m3 0 2 1 1 2 4)])],
  .comb 2861 [(1329,[tN 0 m0]),(649,[tP 1 (m3 0 4 1 1 2 2),tP 1 (m3 0 3 1 2 2 2)])],
  .comb 2862 [(2473,[tN 0 m0]),(649,[tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 1 2 3 3 3)])],
  .comb 2863 [(1337,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 3 2 1 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 2864 [(2476,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 2 3 3)])],
  .comb 2865 [(2477,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2866 [(2479,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2867 [(1710,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 2868 [(1640,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 2 2 1 3 1),tN 0 (m4 0 3 1 1 2 2 3 1)])],
  .comb 2869 [(2148,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 2870 [(2305,[tN 0 m0]),(649,[tP 2 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2871 [(2073,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 1 (m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 2872 [(2487,[tN 0 m0]),(649,[tN 0 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 2 3 3 2),tN 0 (m3 0 2 2 2 3 3)])],
  .comb 2873 [(2309,[tN 0 m0]),(649,[tP 1 (m3 0 3 1 2 3 2),tP 1 (m3 0 2 1 3 3 2),tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m3 0 2 1 2 3 3)])],
  .comb 2874 [(2489,[tN 0 m0]),(649,[tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2875 [(2490,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 2876 [(2492,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 1 2 3 3 2),tN 1 (m4 0 2 1 2 2 3 3 2),tN 1 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 2 1 1 2 3 3 3)])],
  .comb 2877 [(2493,[tN 0 m0]),(649,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2878 [(2312,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 4)])],
  .comb 2879 [(2313,[tN 0 m0]),(649,[tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 2880 [(2314,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 4)])],
  .comb 2881 [(2495,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 3 3 2),tP 2 (m4 0 1 1 2 2 3 3 2),tP 2 (m4 0 1 1 1 2 4 3 2),tP 1 (m4 0 1 1 1 2 3 3 3)])],
  .comb 2882 [(2317,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 3 2 1 3 2),tN 1 (m4 0 2 1 4 2 1 3 2),tN 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 3)])],
  .comb 2883 [(2318,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 2884 [(2497,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 1 2 2 3 2),tN 1 (m4 0 2 1 2 2 2 3 2),tN 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 2 3 3)])],
  .comb 2885 [(2498,[tN 0 m0]),(649,[tN 0 (m4 0 4 1 1 2 1 3 2),tN 0 (m4 0 3 1 2 2 1 3 2)])],
  .comb 2886 [(2499,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 1 2 3 3 1),tN 1 (m4 0 2 1 2 2 3 3 1),tN 1 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2887 [(2500,[tN 0 m0]),(649,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 2888 [(2501,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 3 3 3)])],
  .comb 2889 [(2319,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 3 2 1 3 2),tN 0 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2890 [(2322,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2891 [(2326,[tN 0 m0]),(649,[tN 0 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 2892 [(2327,[tN 0 m0]),(649,[tN 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2893 [(2507,[tN 0 m0]),(649,[tP 2 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2894 [(2508,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2895 [(2510,[tN 0 m0]),(649,[tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 2896 [(2330,[tN 0 m0]),(649,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2897 [(2512,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 2 2 2 3 3)])],
  .comb 2898 [(2513,[tN 0 m0]),(649,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 2 (m3 0 2 2 2 3 2),tP 1 (m3 0 2 2 1 3 3)])],
  .comb 2899 [(2514,[tN 0 m0]),(649,[tP 1 (m3 0 3 2 1 3 2),tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 2900 [(2331,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 2 1 1 3 3)])],
  .comb 2901 [(2332,[tN 0 m0]),(649,[tP 1 (m3 0 3 1 1 3 2),tP 2 (m3 0 2 1 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 2902 [(2333,[tN 0 m0]),(649,[tP 1 (m3 0 3 1 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 2)])],
  .comb 2903 [(2518,[tN 0 m0]),(649,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 2904 [(2337,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 2 2 1 3 4)])],
  .comb 2905 [(2520,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 1 2 3 3 3),tN 1 (m4 0 2 1 2 2 3 3 3),tN 1 (m4 0 2 1 1 2 4 3 3),tN 1 (m4 0 2 1 1 2 3 3 4)])],
  .comb 2906 [(2521,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 1 2 3 3 3),tN 1 (m4 0 1 1 2 2 3 3 3),tN 1 (m4 0 1 1 1 2 4 3 3),tN 1 (m4 0 1 1 1 2 3 3 4)])],
  .comb 2907 [(2339,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 3 2 1 3 3),tN 1 (m4 0 2 1 4 2 1 3 3),tN 1 (m4 0 2 1 3 2 2 3 3),tN 1 (m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 2908 [(2340,[tN 0 m0]),(649,[tN 0 (m4 0 2 1 3 2 1 3 3),tN 1 (m4 0 1 1 4 2 1 3 3),tN 1 (m4 0 1 1 3 2 2 3 3),tN 1 (m4 0 1 1 3 2 1 3 4)])],
  .comb 2909 [(2523,[tN 0 m0]),(649,[tP 2 (m4 0 4 1 1 2 3 3 2),tP 2 (m4 0 3 1 2 2 3 3 2),tP 2 (m4 0 3 1 1 2 4 3 2),tP 1 (m4 0 3 1 1 2 3 3 3)])],
  .comb 2910 [(2342,[tN 0 m0]),(649,[tP 2 (m4 0 4 1 3 2 1 3 2),tP 2 (m4 0 3 1 4 2 1 3 2),tP 2 (m4 0 3 1 3 2 2 3 2),tP 1 (m4 0 3 1 3 2 1 3 3)])],
  .comb 2911 [(2524,[tN 0 m0]),(649,[tP 2 (m4 0 4 1 1 2 3 3 1),tP 2 (m4 0 3 1 2 2 3 3 1),tP 2 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 2912 [(2343,[tN 0 m0]),(649,[tP 2 (m4 0 4 1 3 2 1 3 1),tP 2 (m4 0 3 1 4 2 1 3 1),tP 2 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 2)])],
  .comb 2913 [(2525,[tN 0 m0]),(649,[tP 1 (m4 0 4 1 1 2 2 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 3 3 3)])],
  .comb 2914 [(2344,[tN 0 m0]),(649,[tN 0 (m4 0 3 1 2 2 1 3 3),tN 0 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 3 1 1 2 1 3 4)])],
  .comb 2915 [(2527,[tN 0 m0]),(649,[tP 1 (m4 0 4 1 1 2 1 3 3),tP 1 (m4 0 3 1 2 2 1 3 3),tP 1 (m4 0 3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 2916 [(2347,[tN 0 m0]),(649,[tN 0 (m3 0 1 2 2 3 3),tN 0 (m3 0 1 2 1 3 4)])],
  .comb 2917 [(2529,[tN 0 m0]),(649,[tN 0 (m3 0 4 1 1 3 1),tN 0 (m3 0 3 1 2 3 1)])],
  .comb 2918 [(2530,[tN 0 m0]),(649,[tN 2 (m4 0 1 1 1 2 3 3 1),tN 3 (m3 0 1 2 4 3 1),tN 0 (m3 0 1 2 3 3 2)])],
  .comb 2919 [(2348,[tN 0 m0]),(649,[tN 0 (m3 0 2 1 3 3 1),tN 3 (m3 0 1 1 4 3 1),tN 2 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 2920 [(2349,[tN 0 m0]),(649,[tP 1 (m3 0 2 1 1 3 3),tP 2 (m3 0 1 1 2 3 3)])],
  .comb 2921 [(2531,[tN 0 m0]),(649,[tN 1 (m3 0 3 2 2 3 1),tN 0 (m3 0 3 2 1 3 2)])],
  .comb 2922 [(2350,[tN 0 m0]),(649,[tP 2 (m3 0 4 1 1 3 1),tP 1 (m3 0 3 1 2 3 1)])],
  .comb 2923 [(2532,[tN 0 m0]),(649,[tN 0 (m2 0 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 2924 [(655,[tN 0 m0]),(653,[tN 0 m0])],
  .comb 2925 [(671,[tN 0 m0]),(653,[tP 1 (m2 0 1 2 1)])],
  .comb 2926 [(673,[tN 0 m0]),(653,[tP 1 (m2 0 1 1 1)])],
  .comb 2927 [(719,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 2928 [(722,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2929 [(1694,[tN 0 m0]),(653,[tP 1 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2930 [(767,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2931 [(770,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 2932 [(1566,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m2 1 3 3 1)])],
  .comb 2933 [(809,[tN 0 m0]),(653,[tP 1 (m2 0 1 1 3),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2934 [(2175,[tN 0 m0]),(653,[tN 0 (m2 2 1 3 1)])],
  .comb 2935 [(2548,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 2936 [(1715,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2937 [(1581,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2938 [(1827,[tN 0 m0]),(653,[tP 1 (m3 1 2 2 2 3 1)])],
  .comb 2939 [(2183,[tN 0 m0]),(653,[tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 2940 [(2153,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2941 [(1972,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 2 3 1)])],
  .comb 2942 [(2002,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2943 [(2003,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 2944 [(2119,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 2 2)])],
  .comb 2945 [(2746,[tN 0 m0]),(653,[tN 0 (m2 1 2 2 2)])],
  .comb 2946 [(2747,[tN 0 m0]),(653,[tP 1 (m2 0 1 1 2),tN 0 (m2 0 1 2 2)])],
  .comb 2947 [(905,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 2948 [(2193,[tN 0 m0]),(653,[tP 2 (m3 0 1 1 2 3 2),tN 0 (m3 0 1 1 1 3 3),tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2949 [(2563,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2950 [(2195,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2951 [(1979,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 2952 [(2756,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2953 [(2199,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2954 [(2760,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2955 [(2569,[tN 0 m0]),(653,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 2956 [(2203,[tN 0 m0]),(653,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2957 [(1980,[tN 0 m0]),(653,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2958 [(2762,[tN 0 m0]),(653,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2959 [(2573,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 2960 [(2574,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2961 [(1983,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2962 [(2212,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2963 [(2213,[tN 0 m0]),(653,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 2964 [(1988,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2965 [(2768,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2966 [(2769,[tN 0 m0]),(653,[tP 1 (m2 0 2 2 1)])],
  .comb 2967 [(2583,[tN 0 m0]),(653,[tN 0 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 2968 [(2215,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2969 [(2216,[tN 0 m0]),(653,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2970 [(2066,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2971 [(2072,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 2972 [(2108,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 2973 [(2112,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2974 [(2222,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2975 [(2224,[tN 0 m0]),(653,[tN 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 2976 [(2117,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2977 [(2228,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 2 3 3)])],
  .comb 2978 [(1036,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m3 1 3 2 2 3 1),tN 0 (m3 1 2 2 3 3 1)])],
  .comb 2979 [(2780,[tN 0 m0]),(653,[tN 0 (m3 0 3 1 2 3 1),tN 0 (m3 0 2 1 3 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 2980 [(2784,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 2 3 1),tP 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2981 [(2237,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 1 1 3 3)])],
  .comb 2982 [(1666,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 1 2 3 3 1)])],
  .comb 2983 [(2787,[tN 0 m0]),(653,[tP 1 (m3 0 3 1 1 3 1),tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 2984 [(2597,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 3 2 1 3 1),tP 1 (m2 1 3 3 2)])],
  .comb 2985 [(2240,[tN 0 m0]),(653,[tP 1 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2986 [(2788,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2987 [(1940,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 2988 [(1141,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 2 2 2),tN 0 (m2 1 3 2 2),tN 0 (m2 1 2 2 3)])],
  .comb 2989 [(2790,[tN 0 m0]),(653,[tN 0 (m2 0 3 1 2),tN 0 (m2 0 2 1 3),tN 0 (m3 0 2 1 2 2 1)])],
  .comb 2990 [(2602,[tN 0 m0]),(653,[tN 0 (m3 0 2 2 2 3 2),tN 1 (m4 0 1 1 1 2 2 3 2),tN 1 (m4 0 1 1 1 2 1 3 3)])],
  .comb 2991 [(2793,[tN 0 m0]),(653,[tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 2992 [(2795,[tN 0 m0]),(653,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2993 [(2606,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2994 [(2796,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2995 [(2797,[tN 0 m0]),(653,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 2996 [(2608,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2997 [(2609,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2998 [(2250,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2999 [(2800,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 3000 [(2613,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3001 [(2614,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 1 3 2)])],
  .comb 3002 [(2804,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3003 [(1684,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk5 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step5_ok : checkStepChunk bank (deg3Guards 0) stepChunk5 = true := by
  unfold stepChunk5 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
