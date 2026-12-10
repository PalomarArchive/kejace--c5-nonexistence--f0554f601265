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
  .comb 6833 [(5796,[tN 0 m0]),(6773,[tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 5 2 1 3 3),tN 0 (m2 1 5 3 4),tP 1 (m3 1 3 2 1 3 3),tP 1 (m2 1 3 3 4)])],
  .comb 6834 [(5983,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 4 3 1),tP 1 (m4 0 3 1 2 2 4 3 1),tN 0 (m4 0 3 1 1 2 3 3 1),tN 0 (m4 0 2 1 5 2 3 3 2),tP 1 (m4 0 2 1 3 2 3 3 2),tN 0 (m3 0 2 1 3 2 3),tP 1 (m3 0 2 2 3 3 1),tN 0 (m3 0 1 1 5 3 2),tP 1 (m3 0 1 1 3 3 2)])],
  .comb 6835 [(5805,[tN 0 m0]),(6773,[tP 1 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6836 [(5984,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 1 2 1 3 2),tN 0 (m4 0 3 1 2 2 1 3 2),tP 1 (m3 0 3 2 1 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 1 1 4 3 3),tP 1 (m3 0 1 1 2 3 3),tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 2 3 2),tP 1 (m2 1 3 3 1),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 6837 [(6671,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 0 1 1 2 2 2),tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 4 2 2 3 1),tN 0 (m3 1 4 2 1 3 2),tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 6838 [(5985,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 3 3 1),tP 1 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 5 2 2 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m3 0 2 1 3 2 2),tN 0 (m4 0 2 1 1 2 3 3 1),tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])],
  .comb 6839 [(5400,[tN 0 m0]),(6773,[tP 1 (m2 0 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6840 [(5986,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 1 2 2 3 1),tN 0 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 3 1 1 2 3 3 1),tP 1 (m3 0 3 2 2 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m3 0 2 2 3 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 6841 [(5898,[tN 0 m0]),(6773,[tP 1 (m2 1 1 2 1)])],
  .comb 6842 [(6013,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tP 2 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1),tP 1 (m3 0 1 1 4 3 2),tN 1 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tN 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2),tP 2 (m4 0 1 1 1 2 2 3 1),tP 2 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 2 2 3 2),tN 0 (m2 1 5 3 2),tP 2 (m3 1 4 2 1 3 2),tN 0 (m3 1 3 2 2 3 2),tP 1 (m2 1 3 3 2),tN 0 (m3 1 2 2 2 3 1),tN 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 6843 [(5512,[tN 0 m0]),(6773,[tP 1 (m2 1 2 3 2)])],
  .divGuard 6844 6843 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 6845 [(5699,[tN 0 m0]),(6773,[tP 1 (m3 1 3 2 1 3 2),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 6846 [(5311,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6847 [(6470,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m3 0 2 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 1 1 2 1),tP 1 (m3 0 1 2 3 3 1),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 1 2 2 3 2),tN 0 (m2 1 1 2 2)])],
  .comb 6848 [(4718,[tN 0 m0]),(6773,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 6849 [(6705,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 5 2 2 3 3),tN 0 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6850 [(6614,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 2 2 3 3 3),tN 0 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 6851 [(6615,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 1 1 5 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 3 2 2 3 1),tN 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 6852 [(6573,[tN 0 m0]),(6773,[tP 1 (m3 1 5 2 1 3 3),tP 1 (m3 1 3 2 2 3 2),tN 0 (m3 1 3 2 1 3 3),tP 1 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 6853 [(5211,[tN 0 m0]),(6773,[tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m2 2 1 3 2)])],
  .comb 6854 [(6476,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 5 3 1),tP 1 (m4 0 1 1 1 2 5 3 1),tN 0 (m3 1 4 2 4 3 2),tP 1 (m3 1 2 2 4 3 2),tN 0 (m2 1 2 2 4)])],
  .comb 6855 [(6606,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 3 2 1 3 3),tP 1 (m2 1 3 3 4),tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3),tN 0 (m2 1 1 3 4)])],
  .comb 6856 [(5909,[tN 0 m0]),(6773,[tP 1 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 4 2 2 3 2),tN 0 (m2 1 4 3 4),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 2 2 2 3 2),tP 1 (m2 1 2 3 4),tN 0 (m2 1 2 3 2),tN 0 (m3 1 1 2 3 3 2),tN 0 (m3 1 1 2 2 3 3),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 6857 [(5221,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6858 [(5714,[tN 0 m0]),(6773,[tP 1 (m3 0 2 1 3 3 3),tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 2 1 1 3 3),tP 1 (m2 0 1 3 1)])],
  .comb 6859 [(6706,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 2 3 3),tN 0 (m3 1 1 2 3 3 2),tN 0 (m3 1 1 2 2 3 3)])],
  .comb 6860 [(6583,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 2 2 1 3 3),tN 0 (m4 0 3 1 1 2 1 3 3),tP 1 (m3 0 2 1 4 3 4),tN 0 (m3 0 2 1 2 3 4),tP 1 (m3 0 2 1 2 3 2),tN 0 (m3 0 1 1 4 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 0 1 1 3 3 2),tP 1 (m4 0 1 1 1 2 4 3 2),tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3),tN 0 (m2 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 6861 [(6584,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 2 2 2 3 2),tP 1 (m4 0 3 1 1 2 2 3 2),tN 0 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 6862 [(5919,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 4 2 3 3 1),tN 0 (m4 0 3 1 3 2 3 3 1),tP 2 (m4 0 3 1 2 2 2 3 1),tP 1 (m4 0 2 1 6 2 2 3 2),tN 0 (m4 0 2 1 4 2 2 3 2),tP 1 (m3 0 2 1 4 2 2),tP 1 (m4 0 2 1 3 2 2 3 1),tN 2 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6863 [(6707,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 5 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 5 3 2),tP 1 (m3 0 1 1 5 3 2),tP 1 (m4 0 1 1 4 2 4 3 3),tP 1 (m4 0 1 1 4 2 3 3 2),tP 1 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 2 2 4 3 3),tP 1 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 2 2 2 3 3)])],
  .comb 6864 [(6709,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 3 3 2),tP 1 (m4 0 2 1 3 2 3 3 2),tP 1 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 1 1 6 2 2 3 3),tP 1 (m4 0 1 1 5 2 2 3 2),tP 1 (m4 0 1 1 5 2 1 3 3),tP 1 (m4 0 1 1 5 2 1 3 1),tP 1 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 6865 [(6708,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 5 2 3 3 2),tP 1 (m4 0 3 1 3 2 2 3 2),tP 1 (m4 0 2 1 7 2 2 3 3),tN 0 (m4 0 2 1 5 2 2 3 3),tP 1 (m4 0 2 1 5 2 2 3 1),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 1 1 6 2 2 3 3),tP 1 (m4 0 1 1 5 2 3 3 1),tN 0 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 4 3 2),tN 0 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 1 2 4 3 2),tP 1 (m4 0 1 1 1 2 3 3 3)])],
  .comb 6866 [(6710,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 5 3 1),tN 0 (m4 0 2 1 2 2 5 3 1),tP 1 (m4 0 1 1 5 2 4 3 2),tP 1 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 4 3 2),tP 1 (m3 0 1 1 3 2 4),tP 1 (m4 0 1 1 3 2 3 3 1),tP 1 (m3 1 5 2 4 3 1),tP 1 (m3 1 5 2 3 3 2),tN 0 (m3 1 3 2 4 3 1),tN 0 (m3 1 3 2 3 3 2)])],
  .comb 6867 [(6711,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 3 2 4 3 1),tN 0 (m4 0 3 1 2 2 4 3 1),tP 1 (m4 0 2 1 5 2 3 3 2),tP 1 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 3 3 2),tP 1 (m3 0 2 1 3 2 3),tP 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 1 1 5 2 3 3 1),tP 1 (m4 0 1 1 5 2 2 3 2),tN 0 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 6868 [(6625,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 4 2 3 3 2),tN 0 (m3 1 4 2 2 3 3),tN 0 (m3 1 3 2 2 3 4),tP 1 (m3 1 2 2 3 3 2),tP 1 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 6869 [(6626,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 2 3 3),tN 0 (m4 0 2 1 3 2 3 3 3),tN 0 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 1 1 5 2 1 3 4),tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 5 2 2 3 4),tP 1 (m3 1 4 2 3 3 2),tP 1 (m3 1 4 2 2 3 3),tP 1 (m3 1 3 2 2 3 4),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 6870 [(6712,[tN 0 m0]),(6773,[tP 1 (m3 1 3 2 2 3 2)])],
  .comb 6871 [(6713,[tN 0 m0]),(6773,[tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 6872 [(6487,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 5 3 2),tP 1 (m4 0 1 1 1 2 5 3 2),tN 0 (m3 1 4 2 4 3 3),tP 1 (m3 1 2 2 4 3 3),tN 0 (m3 1 2 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 6873 [(6627,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 4 3 2),tP 1 (m3 1 5 2 3 3 3),tP 1 (m3 1 5 2 3 3 1),tP 1 (m3 1 5 2 2 3 2),tN 0 (m3 1 3 2 3 3 3),tN 0 (m3 1 3 2 2 3 2)])],
  .comb 6874 [(6714,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 3 3 3),tP 1 (m4 0 3 1 3 2 1 3 4),tP 1 (m4 0 2 1 3 2 3 3 3),tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 2 2 1 3 4),tN 0 (m4 0 1 1 6 2 2 3 4),tP 1 (m3 0 1 1 5 3 5),tP 1 (m4 0 1 1 4 2 2 3 4),tN 0 (m4 0 1 1 4 2 2 3 2),tN 0 (m3 0 1 1 3 3 5),tP 1 (m3 0 1 1 3 3 3),tP 1 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 1 4 2 3 3 2),tP 1 (m2 1 4 3 3),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 6875 [(6715,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 5 2 1 3 3),tP 1 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 6876 [(6716,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 5 2 2 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 3 2 2 3 1),tN 0 (m3 1 4 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 6877 [(6717,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 4 2 2 3 2),tN 0 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 1 1 6 2 1 3 3),tN 0 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m3 1 4 2 2 3 1)])],
  .comb 6878 [(6629,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 2 1 4 2 1 3 4),tP 1 (m4 0 2 1 2 2 1 3 4),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 3 2 3 3 2),tN 0 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m4 0 1 1 1 2 2 3 3)])],
  .comb 6879 [(6630,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 4 2 3 3 2),tN 0 (m4 0 3 1 3 2 3 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 6 2 2 3 3),tN 0 (m4 0 2 1 4 2 2 3 3),tP 1 (m4 0 2 1 4 2 2 3 1),tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 4 2 3 3 1),tN 1 (m4 0 1 1 3 2 1 3 4),tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 5 2 2 3 2),tN 0 (m3 1 5 2 1 3 3),tP 1 (m3 1 3 2 2 3 2),tP 1 (m3 1 3 2 1 3 3)])],
  .comb 6880 [(6631,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 6881 [(6325,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 6882 [(6632,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 3 3 1),tP 1 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 2 1 5 2 2 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m3 0 2 1 3 2 2),tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 5 2 2 3 1),tN 0 (m4 0 1 1 5 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 6883 [(6718,[tN 0 m0]),(6773,[tN 1 (m4 0 4 1 5 2 3 3 1),tP 2 (m4 0 3 1 4 2 3 3 1),tN 1 (m4 0 3 1 3 2 2 3 1),tN 1 (m4 0 2 1 7 2 2 3 2),tP 2 (m4 0 2 1 5 2 2 3 2),tN 1 (m3 0 2 1 5 2 2),tN 0 (m4 0 2 1 3 2 3 3 1),tP 3 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 5 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 3 3 1)])],
  .comb 6884 [(6721,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 4 3 3),tN 0 (m3 0 1 1 5 3 2),tN 0 (m4 0 1 1 4 2 3 3 4),tN 0 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 4 2 1 3 4),tP 1 (m4 0 1 1 2 2 3 3 4),tN 0 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 6885 [(6719,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 4 2 3 3 3),tN 0 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 6 2 2 3 4),tP 1 (m4 0 2 1 4 2 2 3 4),tN 0 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 2 3 3),tN 0 (m4 0 1 1 5 2 2 3 4),tP 1 (m3 0 1 1 5 3 2),tN 0 (m4 0 1 1 4 2 3 3 2),tP 1 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 4 2 1 3 4),tP 1 (m4 0 1 1 3 2 2 3 4),tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 2 2 1 3 4)])],
  .comb 6886 [(6720,[tN 0 m0]),(6773,[tN 0 (m4 0 5 1 4 2 3 3 2),tN 0 (m4 0 4 1 2 2 2 3 2),tN 0 (m4 0 3 1 6 2 2 3 3),tP 1 (m4 0 3 1 4 2 2 3 3),tN 0 (m4 0 3 1 4 2 2 3 1),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 1 2 2 3 2),tN 0 (m4 0 2 1 5 2 2 3 3),tN 0 (m4 0 2 1 4 2 3 3 1),tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 1 1 3 2 4 3 2),tP 1 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 1 2 4 3 2),tN 0 (m4 0 1 1 1 2 3 3 3)])],
  .comb 6887 [(6636,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 4 3 2),tN 0 (m4 0 1 1 2 2 3 3 3),tP 1 (m3 1 5 2 3 3 3),tP 1 (m3 1 5 2 2 3 4),tP 1 (m3 1 5 2 2 3 2),tP 1 (m3 1 5 2 1 3 3),tN 0 (m3 1 3 2 3 3 3),tP 1 (m3 1 3 2 3 3 1),tN 0 (m3 1 3 2 2 3 4),tN 0 (m3 1 3 2 1 3 3)])],
  .comb 6888 [(6499,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 4 3 2),tN 0 (m4 0 2 1 1 2 4 3 2),tP 1 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 6889 [(6723,[tN 0 m0]),(6773,[tP 2 (m4 0 3 1 1 2 2 3 3),tP 1 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3),tN 0 (m4 0 2 1 1 2 2 3 2),tN 1 (m3 0 2 2 2 3 3),tP 1 (m4 0 1 1 5 2 1 3 2),tP 2 (m3 0 1 1 5 3 3),tN 0 (m4 0 1 1 3 2 3 3 2),tN 1 (m4 0 1 1 3 2 1 3 2),tN 1 (m3 0 1 1 3 3 3),tP 1 (m4 0 1 1 1 2 3 3 2),tN 0 (m4 0 1 1 1 2 2 3 3)])],
  .comb 6890 [(6722,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 2 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 1 1 6 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 6891 [(6639,[tN 0 m0]),(6773,[tN 0 (m4 0 5 1 3 2 3 3 2),tP 1 (m4 0 4 1 2 2 3 3 2),tN 0 (m4 0 4 1 1 2 2 3 2),tN 0 (m4 0 3 1 5 2 2 3 3),tP 1 (m4 0 3 1 3 2 2 3 3),tN 0 (m4 0 3 1 3 2 2 3 1),tP 1 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 1 3 4),tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tN 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 6892 [(5998,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 3 3 2),tP 1 (m4 0 3 1 2 2 3 3 2),tN 0 (m4 0 3 1 1 2 2 3 2),tN 0 (m4 0 2 1 5 2 2 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 3 2 2 3 1),tP 1 (m3 0 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 6893 [(6726,[tN 0 m0]),(6773,[tN 0 (m2 1 3 3 2)])],
  .comb 6894 [(6727,[tN 0 m0]),(6773,[tN 0 (m3 1 5 2 1 3 3),tP 1 (m2 1 4 3 1),tP 1 (m3 1 3 2 1 3 3),tN 0 (m3 1 3 2 1 3 1)])],
  .comb 6895 [(6501,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 1 1 2 2 3 3 1),tP 1 (m3 1 5 2 2 3 2),tN 0 (m3 1 3 2 2 3 2),tP 1 (m2 1 3 2 2)])],
  .comb 6896 [(6640,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m3 0 2 1 2 2 1),tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 5 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m3 0 1 1 3 2 1),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 6897 [(6742,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 3 3 2),tP 1 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 6 2 2 3 3),tP 1 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 5 2 1 3 1),tN 0 (m4 0 1 1 4 2 3 3 2),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 1 5 2 3 3 2),tN 0 (m3 1 5 2 2 3 3),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 2 3 3)])],
  .comb 6898 [(6731,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 4 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 1 1 5 2 3 3 3),tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m3 1 5 2 3 3 2),tN 0 (m3 1 5 2 2 3 3),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 2 3 3)])],
  .comb 6899 [(6730,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 5 2 3 3 3),tN 0 (m4 0 1 1 4 2 3 3 2),tN 0 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 1 5 2 3 3 2),tN 0 (m3 1 5 2 2 3 3),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 2 3 3)])],
  .comb 6900 [(6729,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 4 2 3 3 2),tN 0 (m4 0 3 1 3 2 4 3 2),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 6 2 2 3 3),tN 0 (m4 0 1 1 5 2 3 3 3),tN 0 (m4 0 1 1 5 2 2 3 2),tN 0 (m4 0 1 1 5 2 1 3 3),tP 1 (m3 0 1 1 5 3 2),tN 0 (m4 0 1 1 4 2 3 3 2),tN 1 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 1),tP 1 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 6901 [(6728,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 3 1 2 2 5 3 2),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 1 2 5 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 4 2 4 3 3),tP 1 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 4 3 2),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 2 2 4 3 3),tP 1 (m4 0 1 1 2 2 4 3 1),tP 1 (m4 0 1 1 1 2 4 3 2),tP 1 (m4 0 1 1 1 2 3 3 3)])],
  .comb 6902 [(6647,[tN 0 m0]),(6773,[tP 1 (m4 0 1 1 3 2 2 3 4),tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 2 3 3),tN 0 (m3 1 1 2 3 3 2),tN 0 (m3 1 1 2 2 3 3)])],
  .comb 6903 [(6586,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 2 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 5 2 1 3 4),tP 1 (m4 0 2 1 3 2 1 3 4),tN 0 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 4),tN 1 (m4 0 1 1 4 2 1 3 2)])],
  .comb 6904 [(6565,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 4 2 4 3 2),tN 0 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 2 1 6 2 3 3 3),tN 0 (m4 0 2 1 4 2 3 3 3),tP 1 (m4 0 2 1 4 2 3 3 1),tP 1 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 4 2 3 3 2),tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 1 2 4 3 2),tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 6905 [(6648,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 4 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 1 1 5 2 3 3 3),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 1 4 2 3 3 1),tP 1 (m3 1 4 2 2 3 2),tN 0 (m3 1 2 2 3 3 1),tN 0 (m3 1 2 2 2 3 2)])],
  .comb 6906 [(6733,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 1 1 4 2 3 3 3),tP 1 (m4 0 1 1 4 2 2 3 4),tN 0 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 2 2 3 3 3),tN 0 (m4 0 1 1 2 2 2 3 4)])],
  .comb 6907 [(6755,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 4 2 3 3 2),tN 0 (m4 0 2 1 4 2 2 3 3),tN 0 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 1 1 5 2 3 3 2),tP 1 (m4 0 1 1 5 2 2 3 3),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 3 2 3 3 2),tN 0 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 6908 [(6732,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 4 3 2),tP 1 (m4 0 3 1 3 2 5 3 2),tP 1 (m4 0 2 1 3 2 4 3 2),tN 0 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 1 1 6 2 3 3 3),tP 1 (m4 0 1 1 5 2 4 3 3),tP 1 (m4 0 1 1 5 2 1 3 2),tP 1 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 4 3 3),tP 1 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 4 2 3 3 2),tN 0 (m3 1 4 2 2 3 3),tP 1 (m3 1 2 2 3 3 2),tP 1 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 6909 [(6760,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 4 2 4 3 2),tN 0 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 1 1 6 2 3 3 3),tN 0 (m4 0 1 1 5 2 4 3 3),tN 0 (m4 0 1 1 4 2 4 3 2),tN 1 (m4 0 1 1 4 2 3 3 3),tP 1 (m4 0 1 1 4 2 3 3 1),tP 1 (m4 0 1 1 3 2 4 3 3),tN 0 (m4 0 1 1 3 2 4 3 1),tP 1 (m4 0 1 1 2 2 4 3 2),tP 1 (m4 0 1 1 2 2 3 3 3)])],
  .comb 6910 [(6653,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 4 2 4 3 2),tP 1 (m4 0 3 1 3 2 4 3 2),tN 1 (m4 0 3 1 2 2 3 3 2),tN 0 (m4 0 2 1 6 2 3 3 3),tP 1 (m4 0 2 1 4 2 3 3 3),tN 0 (m4 0 2 1 4 2 3 3 1),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 1 1 5 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 4 3 2),tN 0 (m3 1 4 2 2 3 2),tN 0 (m3 1 4 2 1 3 3),tP 1 (m3 1 2 2 2 3 2),tP 1 (m3 1 2 2 1 3 3)])],
  .comb 6911 [(6654,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 6912 [(6588,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 3 3 3),tN 0 (m4 0 3 1 3 2 4 3 3),tP 1 (m4 0 3 1 3 2 1 3 4),tP 1 (m4 0 2 1 5 2 3 3 3),tP 1 (m4 0 2 1 4 2 4 3 3),tN 0 (m4 0 2 1 4 2 1 3 4),tP 1 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 1 3 4),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 6 2 2 3 4),tN 0 (m4 0 1 1 5 2 3 3 4),tP 1 (m3 0 1 1 5 3 5),tN 0 (m4 0 1 1 4 2 3 3 3),tP 1 (m4 0 1 1 4 2 2 3 4),tN 1 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 3 2 4 3 3),tP 1 (m4 0 1 1 3 2 3 3 4),tP 2 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 4),tN 0 (m3 0 1 1 3 3 5),tP 1 (m3 0 1 1 3 3 3),tN 0 (m4 0 1 1 2 2 1 3 3),tN 0 (m4 0 1 1 1 2 3 3 2),tN 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 1 7 2 2 3 4),tP 1 (m3 1 6 2 3 3 4),tN 0 (m2 1 6 3 5),tN 0 (m3 1 5 2 2 3 4),tP 2 (m3 1 5 2 2 3 2),tN 0 (m3 1 4 2 3 3 4),tN 1 (m3 1 4 2 2 3 3),tP 1 (m2 1 4 3 5),tN 0 (m2 1 4 3 3),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tP 2 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 6913 [(6578,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 1 1 1 2 4 3 3),tN 0 (m3 1 4 2 3 3 4),tP 1 (m2 1 3 3 4),tP 1 (m3 1 2 2 3 3 4),tN 0 (m3 1 2 2 3 3 2)])],
  .comb 6914 [(6749,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 5 3 2),tP 1 (m4 0 1 1 1 2 5 3 2),tN 0 (m3 1 4 2 4 3 3),tP 1 (m3 1 2 2 4 3 3),tN 0 (m3 1 2 2 4 3 1)])],
  .comb 6915 [(6579,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 3 2 5 3 1),tN 0 (m4 0 1 1 2 2 5 3 1),tP 1 (m3 1 5 2 4 3 2),tN 0 (m3 1 3 2 4 3 2),tP 1 (m2 1 3 2 4)])],
  .comb 6916 [(6672,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 4 2 4 3 1),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 6 2 3 3 2),tP 1 (m3 1 5 2 1 3 3),tP 1 (m3 1 4 2 3 3 2),tN 0 (m2 1 4 2 3),tN 0 (m3 1 3 2 1 3 3),tP 1 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 6917 [(6674,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m3 0 2 1 2 2 1),tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 1 1 5 2 1 3 2),tN 0 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 0 1 1 2 2 2)])],
  .comb 6918 [(6580,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 0 1 2 3 3 1),tN 0 (m3 1 5 2 2 3 2),tN 0 (m3 1 4 2 3 3 2),tP 1 (m3 1 3 2 2 3 2),tN 0 (m2 1 3 2 2),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 6919 [(6678,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 1 1 5 2 1 3 2),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m3 0 1 1 3 2 1),tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m3 0 1 1 2 3 2),tN 0 (m3 1 5 2 2 3 4),tP 2 (m3 1 4 2 1 3 2),tP 1 (m3 1 3 2 2 3 4),tN 0 (m3 1 3 2 2 3 2),tN 1 (m3 1 2 2 1 3 2)])],
  .comb 6920 [(6750,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 1 3 3),tN 0 (m4 0 2 1 4 2 3 3 2),tN 0 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 2 1 1 2 1 3 3),tP 1 (m3 0 1 1 4 3 4),tP 1 (m4 0 1 1 3 2 3 3 2),tN 0 (m3 0 1 1 2 3 4),tP 2 (m3 0 1 1 2 3 2),tP 1 (m3 0 1 2 4 3 2),tN 0 (m3 1 6 2 2 3 3),tP 1 (m3 1 4 2 2 3 3),tN 0 (m3 1 4 2 2 3 1),tN 0 (m3 1 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 6921 [(6736,[tN 0 m0]),(6773,[tN 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m3 0 1 1 3 3 3),tN 0 (m4 0 1 1 2 2 1 3 3),tN 0 (m3 0 1 1 2 3 4),tP 1 (m3 0 1 1 2 3 2),tP 2 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 1 1 2 1),tN 0 (m3 1 4 2 2 3 3),tN 0 (m3 1 4 2 1 3 4),tP 1 (m3 1 2 2 2 3 3),tP 1 (m3 1 2 2 1 3 4)])],
  .comb 6922 [(6748,[tN 0 m0]),(6773,[tP 1 (m3 0 2 1 3 3 2),tP 1 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 1 1 3 2),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3),tN 0 (m3 0 1 1 2 3 2),tN 1 (m3 0 1 2 2 3 2),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 6923 [(6737,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m3 1 4 2 4 3 1),tN 0 (m3 1 4 2 3 3 2),tP 1 (m3 1 2 2 4 3 1),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 6924 [(6738,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 6925 [(6739,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 3 2 5 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 1 1 2 2 5 3 2),tP 1 (m4 0 1 1 1 2 4 3 2),tP 1 (m3 1 5 2 4 3 3),tN 0 (m3 1 4 2 3 3 3),tN 0 (m3 1 3 2 4 3 3),tP 1 (m3 1 3 2 4 3 1),tP 1 (m3 1 3 2 1 3 2),tP 1 (m3 1 2 2 3 3 3),tN 0 (m3 1 2 2 3 3 1)])],
  .comb 6926 [(6740,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 4 3 3),tN 0 (m4 0 3 1 2 2 5 3 3),tP 1 (m4 0 3 1 2 2 3 3 3),tP 1 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 1 2 5 3 3),tN 0 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 1 1 5 2 3 3 4),tN 0 (m4 0 1 1 4 2 4 3 4),tP 1 (m4 0 1 1 4 2 2 3 4),tP 1 (m4 0 1 1 3 2 3 3 4),tN 0 (m4 0 1 1 3 2 3 3 2),tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 3 3 3),tP 1 (m4 0 1 1 2 2 4 3 4),tN 0 (m4 0 1 1 2 2 4 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 1 3 2 3 3 3),tP 1 (m3 1 3 2 2 3 4),tN 0 (m3 1 1 2 3 3 3),tN 0 (m3 1 1 2 2 3 4)])],
  .comb 6927 [(6694,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 3 1 2 2 5 3 2),tN 0 (m4 0 3 1 2 2 3 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 1 2 5 3 2),tP 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 4 2 4 3 3),tN 0 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 2 2 4 3 3),tP 1 (m4 0 1 1 2 2 4 3 1),tP 1 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6928 [(6741,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 2 2 4 3 2),tN 0 (m4 0 3 1 3 2 4 3 2),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m4 0 2 1 4 2 3 3 3),tP 1 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 3),tP 1 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 2 3 3),tN 0 (m3 1 1 2 3 3 2),tN 0 (m3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 6929 [(6761,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 4 2 4 3 1),tN 1 (m4 0 3 1 3 2 3 3 1),tN 0 (m4 0 2 1 3 2 4 3 1),tP 2 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 6 2 3 3 2),tN 1 (m4 0 1 1 5 2 2 3 2),tN 0 (m4 0 1 1 4 2 3 3 2),tP 1 (m3 0 1 1 4 2 3),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tN 1 (m3 0 1 1 3 2 2),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6930 [(6743,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 4 2 4 3 2),tN 0 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 1 1 3 2 4 3 2),tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 1 2 4 3 2),tP 1 (m3 1 6 2 3 3 3),tN 0 (m3 1 5 2 1 3 4),tN 1 (m3 1 4 2 3 3 3),tP 1 (m3 1 4 2 3 3 1),tP 1 (m3 1 3 2 1 3 4),tN 1 (m3 1 3 2 1 3 2),tP 1 (m3 1 2 2 3 3 3),tN 0 (m3 1 2 2 3 3 1)])],
  .comb 6931 [(6763,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 5 3 1),tP 1 (m4 0 3 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 5 3 1),tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 5 2 4 3 2),tP 1 (m4 0 1 1 5 2 2 3 2),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 4 3 2),tN 0 (m3 0 1 1 3 2 4),tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m3 0 1 1 3 2 2),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6932 [(6662,[tN 0 m0]),(6773,[tN 1 (m4 0 3 1 4 2 4 3 2),tP 2 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tN 1 (m4 0 1 1 6 2 3 3 3),tP 1 (m4 0 1 1 5 2 3 3 2),tP 1 (m4 0 1 1 5 2 2 3 3),tP 2 (m4 0 1 1 4 2 3 3 3),tN 1 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 3 2 3 3 2),tN 0 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 6933 [(6691,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 4 2 3 3 3),tN 0 (m4 0 2 1 4 2 5 3 2),tN 0 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 1 1 6 2 2 3 4),tN 0 (m4 0 1 1 4 2 2 3 4),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 5 3 2),tN 0 (m3 1 6 2 4 3 3),tP 1 (m3 1 4 2 4 3 3),tN 0 (m3 1 4 2 4 3 1)])],
  .comb 6934 [(6689,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 2 3 4),tP 1 (m4 0 2 1 4 2 4 3 3),tP 1 (m4 0 2 1 3 2 2 3 4),tN 0 (m4 0 1 1 6 2 1 3 5),tP 1 (m4 0 1 1 4 2 1 3 5),tN 0 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 3 2 4 3 3),tP 1 (m3 1 6 2 3 3 4),tN 0 (m3 1 4 2 3 3 4),tP 1 (m3 1 4 2 3 3 2)])],
  .comb 6935 [(6766,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 4 2 5 3 1),tN 0 (m4 0 3 1 4 2 4 3 2),tN 0 (m4 0 2 1 3 2 5 3 1),tP 1 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 1 1 6 2 4 3 2),tN 0 (m4 0 1 1 6 2 3 3 3),tN 0 (m4 0 1 1 4 2 4 3 2),tP 1 (m3 0 1 1 4 2 4),tP 1 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 4 2 3 3 1)])],
  .comb 6936 [(6687,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 3 3 4),tP 1 (m4 0 2 1 3 2 5 3 3),tP 1 (m4 0 2 1 2 2 3 3 4),tN 0 (m4 0 1 1 5 2 2 3 5),tP 1 (m4 0 1 1 3 2 2 3 5),tN 0 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 2 2 5 3 3),tP 1 (m3 1 5 2 4 3 4),tN 0 (m3 1 3 2 4 3 4),tP 1 (m3 1 3 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 6937 [(6764,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 4 2 4 3 1),tP 1 (m4 0 4 1 4 2 3 3 2),tP 1 (m4 0 3 1 3 2 4 3 1),tN 0 (m4 0 3 1 3 2 3 3 2),tN 0 (m4 0 2 1 6 2 3 3 2),tP 1 (m4 0 2 1 6 2 2 3 3),tP 1 (m4 0 2 1 4 2 3 3 2),tN 0 (m3 0 2 1 4 2 3),tN 0 (m4 0 2 1 4 2 2 3 3),tP 1 (m4 0 2 1 4 2 2 3 1)])],
  .comb 6938 [(6700,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 5 3 3),tP 1 (m4 0 2 1 1 2 5 3 3),tN 0 (m4 0 1 1 4 2 4 3 4),tP 1 (m4 0 1 1 4 2 1 3 5),tN 0 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 2 2 4 3 4),tN 0 (m4 0 1 1 2 2 4 3 2)])],
  .comb 6939 [(6758,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 3 2 4 3 3),tP 1 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 5 2 3 3 4),tP 1 (m4 0 2 1 4 2 3 3 3),tP 1 (m4 0 2 1 4 2 2 3 4),tP 2 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 3 2 3 3 4),tN 0 (m4 0 2 1 3 2 3 3 2),tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 2 1 2 2 2 3 4),tP 1 (m4 0 1 1 5 2 3 3 3),tP 1 (m4 0 1 1 5 2 2 3 4),tN 0 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 2 3 4)])],
  .comb 6940 [(6702,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 2 2 4 3 3),tP 1 (m4 0 3 1 1 2 4 3 3),tN 0 (m4 0 2 1 4 2 3 3 4),tP 1 (m4 0 2 1 3 2 1 3 5),tP 1 (m4 0 2 1 2 2 3 3 4),tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 4 2 1 3 3),tN 0 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 6941 [(6703,[tN 0 m0]),(6773,[tN 0 (m4 0 4 1 2 2 5 3 2),tP 1 (m4 0 3 1 1 2 5 3 2),tN 0 (m4 0 2 1 4 2 4 3 3),tP 1 (m4 0 2 1 3 2 2 3 4),tP 1 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 3 3 2),tP 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 1 2 3 3 2),tN 0 (m4 0 1 1 1 2 2 3 3)])],
  .comb 6942 [(6767,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 3 2 3 3 2),tP 1 (m4 0 1 1 5 2 4 3 2),tP 1 (m4 0 1 1 5 2 3 3 3),tN 0 (m4 0 1 1 3 2 4 3 2),tN 0 (m4 0 1 1 3 2 3 3 3)])],
  .comb 6943 [(6754,[tN 0 m0]),(6773,[tP 1 (m4 0 5 1 4 2 3 3 3),tN 1 (m4 0 4 1 3 2 3 3 3),tP 1 (m4 0 4 1 2 2 2 3 3),tP 1 (m4 0 3 1 6 2 2 3 4),tN 0 (m4 0 3 1 4 2 2 3 4),tP 1 (m4 0 3 1 4 2 2 3 2),tP 2 (m4 0 3 1 2 2 3 3 3),tN 0 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 2 1 5 2 2 3 4),tP 2 (m4 0 2 1 4 2 2 3 3),tP 1 (m4 0 2 1 3 2 2 3 4),tN 0 (m4 0 2 1 3 2 2 3 2),tN 1 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6944 [(6762,[tN 0 m0]),(6773,[tP 1 (m4 0 4 1 3 2 5 3 1),tN 0 (m4 0 4 1 3 2 4 3 2),tN 0 (m4 0 3 1 2 2 5 3 1),tP 1 (m4 0 3 1 2 2 4 3 2),tP 1 (m4 0 2 1 5 2 4 3 2),tN 0 (m4 0 2 1 5 2 3 3 3),tN 0 (m4 0 2 1 3 2 4 3 2),tP 1 (m3 0 2 1 3 2 4),tP 1 (m4 0 2 1 3 2 3 3 3),tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 4 2 3 3 1),tN 0 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 6945 [(6550,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 5 3 3),tN 0 (m4 0 2 1 2 2 4 3 4),tP 1 (m4 0 1 1 1 2 5 3 3),tP 1 (m4 0 1 1 1 2 4 3 4),tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 4 2 4 3 4),tN 0 (m3 1 4 2 3 3 5),tN 0 (m3 1 3 2 3 3 2),tP 1 (m3 1 2 2 4 3 4),tN 0 (m3 1 2 2 4 3 2),tP 1 (m3 1 2 2 3 3 5),tN 0 (m3 1 2 2 3 3 3),tP 1 (m3 1 2 2 1 3 5),tP 1 (m3 1 1 2 3 3 2)])],
  .comb 6946 [(6551,[tN 0 m0]),(6773,[tN 0 (m4 0 5 1 3 2 3 3 1),tP 1 (m4 0 4 1 4 2 3 3 1),tN 0 (m4 0 4 1 3 2 2 3 1),tP 1 (m4 0 4 1 2 2 3 3 1),tN 1 (m4 0 4 1 1 2 2 3 1),tN 0 (m4 0 3 1 5 2 2 3 2),tN 0 (m4 0 3 1 3 2 3 3 1),tP 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m3 0 3 1 3 2 2),tP 1 (m4 0 3 1 2 2 2 3 1),tP 2 (m3 0 3 2 2 3 1),tP 1 (m4 0 2 1 6 2 2 3 2),tN 0 (m4 0 2 1 5 2 1 3 2),tN 0 (m4 0 2 1 4 2 2 3 2),tP 1 (m3 0 2 1 4 2 2),tP 2 (m4 0 2 1 3 2 1 3 2),tN 0 (m3 0 2 1 3 2 1),tP 1 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 1 2 4 3 1)])],
  .comb 6947 [(6607,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 4 2 5 3 1),tP 1 (m4 0 2 1 3 2 6 3 1),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 1 1 3 2 5 3 1),tN 0 (m4 0 1 1 2 2 6 3 1),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 1 2 4 3 2),tP 1 (m3 1 6 2 4 3 2),tP 1 (m3 1 5 2 5 3 2),tN 0 (m3 1 5 2 2 3 3),tN 0 (m3 1 4 2 4 3 2),tP 1 (m2 1 4 2 4),tN 0 (m3 1 4 2 3 3 3),tN 0 (m3 1 3 2 5 3 2),tP 1 (m2 1 3 2 5),tP 1 (m3 1 3 2 2 3 3),tN 0 (m3 1 3 2 2 3 1),tP 1 (m3 1 2 2 3 3 3),tN 0 (m3 1 2 2 3 3 1)])],
  .comb 6948 [(6608,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 4 2 1 3 2),tP 1 (m4 0 2 1 5 2 4 3 1),tP 1 (m4 0 2 1 4 2 5 3 1),tN 0 (m4 0 2 1 4 2 3 3 1),tP 1 (m4 0 2 1 3 2 1 3 2),tN 0 (m3 0 1 1 6 3 3),tN 0 (m4 0 1 1 4 2 4 3 1),tP 1 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 4 3 1),tN 0 (m4 0 1 1 3 2 5 3 1),tP 1 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 1 7 2 3 3 2),tP 1 (m3 1 6 2 4 3 2),tN 0 (m3 1 6 2 2 3 2),tN 0 (m3 1 5 2 3 3 2),tP 1 (m2 1 5 2 3),tP 1 (m3 1 5 2 1 3 2),tN 0 (m3 1 4 2 4 3 2),tP 1 (m2 1 4 2 4),tP 1 (m3 1 4 2 2 3 2),tN 0 (m2 1 4 2 2),tN 0 (m3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 6949 [(6576,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 2 2 4 3 4),tN 0 (m4 0 1 1 1 2 4 3 4),tP 1 (m3 1 4 2 3 3 5),tN 0 (m3 1 2 2 3 3 5),tP 1 (m3 1 2 2 3 3 3),tN 0 (m3 1 2 2 1 3 5)])],
  .comb 6950 [(6753,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 5 2 3 3 3),tN 0 (m4 0 3 1 3 2 3 3 3),tN 0 (m4 0 3 1 3 2 2 3 4),tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 2 2 1 3 4),tN 1 (m4 0 2 1 4 2 3 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 2 2 2 3 4),tN 0 (m4 0 2 1 1 2 2 3 3),tN 0 (m4 0 2 1 1 2 1 3 4),tP 1 (m4 0 1 1 7 2 2 3 4),tN 1 (m4 0 1 1 5 2 2 3 4),tP 1 (m4 0 1 1 5 2 2 3 2),tN 0 (m4 0 1 1 5 2 1 3 5),tN 0 (m4 0 1 1 4 2 3 3 4),tN 1 (m4 0 1 1 4 2 2 3 5),tP 1 (m3 0 1 1 4 3 5),tP 1 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 2 3 4),tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 5),tN 0 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 2 2 3 3 4),tP 2 (m4 0 1 1 2 2 2 3 5),tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 0 1 1 2 3 5),tP 1 (m3 0 1 1 2 3 3),tN 0 (m3 1 6 2 2 3 4),tP 1 (m3 1 5 2 3 3 2),tP 1 (m3 1 4 2 2 3 4),tN 0 (m3 1 4 2 2 3 2),tN 0 (m3 1 3 2 3 3 2)])],
  .comb 6951 [(6679,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 4 2 4 3 2),tN 0 (m4 0 2 1 3 2 6 3 1),tP 1 (m4 0 2 1 3 2 3 3 2),tP 1 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 1 1 3 2 4 3 2),tP 1 (m4 0 1 1 2 2 6 3 1),tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 1 2 4 3 2),tN 0 (m3 1 6 2 3 3 3),tN 0 (m3 1 5 2 5 3 2),tN 0 (m3 1 5 2 4 3 3),tP 1 (m3 1 5 2 2 3 3),tP 2 (m3 1 4 2 3 3 3),tN 0 (m3 1 4 2 3 3 1),tP 1 (m3 1 3 2 5 3 2),tN 0 (m2 1 3 2 5),tP 1 (m3 1 3 2 4 3 3),tN 0 (m3 1 3 2 2 3 3),tP 1 (m3 1 3 2 2 3 1),tN 0 (m3 1 2 2 3 3 3),tP 1 (m3 1 2 2 3 3 1)])],
  .comb 6952 [(6751,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 1),tP 1 (m4 0 2 1 5 2 2 3 3),tN 0 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 1 1 4 2 4 3 1),tN 0 (m4 0 1 1 4 2 3 3 2),tP 1 (m4 0 1 1 2 2 4 3 1),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 6953 [(6681,[tN 0 m0]),(6773,[tP 2 (m4 0 6 1 3 2 2 3 1),tP 2 (m4 0 5 1 4 2 2 3 1),tP 2 (m4 0 5 1 3 2 3 3 1),tN 1 (m4 0 5 1 2 2 2 3 1),tN 2 (m4 0 4 1 3 2 2 3 1),tN 1 (m4 0 4 1 2 2 3 3 1),tP 2 (m4 0 3 1 6 2 1 3 2),tP 1 (m4 0 3 1 5 2 2 3 2),tN 1 (m4 0 3 1 4 2 1 3 2),tP 2 (m3 0 3 1 4 2 1),tN 0 (m4 0 3 1 3 2 2 3 2),tP 1 (m3 0 3 1 3 2 2),tP 1 (m4 0 3 1 2 2 2 3 1),tN 1 (m4 0 2 1 5 2 1 3 2),tP 2 (m4 0 2 1 3 2 1 3 2),tN 0 (m3 0 2 1 3 2 1)])],
  .comb 6954 [(6752,[tN 0 m0]),(6773,[tP 1 (m4 0 5 1 3 2 3 3 3),tN 0 (m4 0 4 1 2 2 3 3 3),tP 1 (m4 0 4 1 1 2 2 3 3),tP 1 (m4 0 3 1 5 2 2 3 4),tN 0 (m4 0 3 1 3 2 2 3 4),tP 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m3 0 3 1 2 3 3),tN 0 (m3 0 3 2 2 3 3),tP 1 (m4 0 2 1 5 2 1 3 4),tP 2 (m3 0 2 1 5 3 5),tP 1 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 3 2 1 3 4),tN 1 (m3 0 2 1 3 3 5),tN 1 (m3 0 2 1 3 3 3),tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m3 0 2 1 2 3 4),tN 0 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3),tN 0 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 4 2 1 3 4),tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4),tP 1 (m3 0 1 1 2 3 3),tP 1 (m3 0 1 2 2 3 3)])],
  .comb 6955 [(6904,[tP 1 m0]),(6844,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6956 [(6830,[tP 1 m0]),(6844,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 6957 [(6912,[tP 1 m0]),(6844,[tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 6958 [(6913,[tP 1 m0]),(6844,[tP 1 (m2 1 1 3 1)])],
  .comb 6959 [(6919,[tP 1 m0]),(6844,[tP 1 (m2 0 1 3 1)])],
  .comb 6960 [(6874,[tP 1 m0]),(6844,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 6961 [(6871,[tP 1 m0]),(6844,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6962 [(6872,[tP 1 m0]),(6844,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6963 [(6870,[tP 1 m0]),(6844,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 6964 [(6853,[tP 1 m0]),(6844,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 6965 [(3870,[tP 1 m0]),(6844,[tN 0 (m1 2 1)])],
  .comb 6966 [(6936,[tP 1 m0]),(6844,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6967 [(6881,[tP 1 m0]),(6844,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 6968 [(6934,[tP 1 m0]),(6844,[tN 0 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 6969 [(6933,[tP 1 m0]),(6844,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6970 [(4462,[tP 1 m0]),(6844,[tP 1 (m1 2 1)])],
  .comb 6971 [(6945,[tP 1 m0]),(6844,[tP 1 (m2 2 1 3 2)])],
  .comb 6972 [(6949,[tP 1 m0]),(6844,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 6973 [(6950,[tP 1 m0]),(6844,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6974 [(6888,[tP 1 m0]),(6844,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6975 [(6954,[tP 1 m0]),(6892,[tP 1 (m2 0 1 3 1)])],
  .comb 6976 [(6946,[tP 1 m0]),(6918,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 6977 [(6953,[tP 1 m0]),(6918,[tP 1 (m1 0 1)])],
  .comb 6978 [(6947,[tP 1 m0]),(6916,[tP 1 (m1 2 1)])],
  .comb 6979 [(6948,[tP 1 m0]),(6916,[tP 1 (m1 1 1)])],
  .comb 6980 [(6951,[tP 1 m0]),(6916,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 6981 [(6976,[tN 0 m0]),(6917,[tP 1 (m1 0 1)])],
  .comb 6982 [(6977,[tN 0 m0]),(6917,[tP 1 (m1 0 1)])],
  .comb 6983 [(6978,[tN 0 m0]),(6915,[tP 1 (m1 2 1)])],
  .comb 6984 [(6979,[tN 0 m0]),(6915,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 6985 [(6980,[tN 0 m0]),(6915,[tN 0 (m1 2 1)])],
  .comb 6986 [(6957,[tP 1 m0]),(6920,[tN 0 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 6987 [(6973,[tP 1 m0]),(6920,[tN 0 (m1 3 1)])],
  .comb 6988 [(6975,[tN 0 m0]),(6921,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 6989 [(6952,[tN 0 m0]),(6923,[tP 1 (m1 0 1)])],
  .comb 6990 [(6972,[tP 1 m0]),(6958,[tP 1 (m1 3 1)])],
  .comb 6991 [(6988,[tP 1 m0]),(6922,[tN 0 (m1 3 1)])],
  .comb 6992 [(6986,[tP 1 m0]),(6959,[tN 0 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 6993 [(6926,[tP 1 m0]),(6859,[tN 0 (m1 3 1)])],
  .divGuard 6994 6993 2,
  .comb 6995 [(6928,[tP 1 m0]),(6859,[tN 0 m0])],
  .comb 6996 [(6805,[tN 0 m0]),(2472,[tN 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 6997 [(5171,[tN 0 m0]),(2472,[tN 0 (m1 2 1)])],
  .comb 6998 [(3589,[tN 0 (m1 1 1)]),(2472,[tN 0 (m1 2 2),tP 2 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .divGuard 6999 6998 3,
  .divGuard 7000 6999 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .divGuard 7001 7000 5,
  .comb 7002 [(6807,[tN 0 (m1 1 1)]),(2472,[tP 1 (m1 0 1)])],
  .comb 7003 [(3592,[tN 0 (m1 1 1)]),(2472,[tP 2 (m1 2 2),tN 0 (m2 2 1 3 1),tN 0 m0])],
  .divGuard 7004 7003 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .divGuard 7005 7004 4,
  .divGuard 7006 7005 5,
  .comb 7007 [(3596,[tN 0 (m1 1 1)]),(2472,[tN 0 (m2 2 1 3 1),tP 1 m0])],
  .divGuard 7008 7007 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .divGuard 7009 7008 4,
  .divGuard 7010 7009 5,
  .comb 7011 [(3601,[tN 0 (m1 1 1)]),(2472,[tN 0 (m1 2 1),tP 1 (m1 3 1)])],
  .divGuard 7012 7011 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .divGuard 7013 7012 4,
  .divGuard 7014 7013 5,
  .comb 7015 [(5118,[tN 0 m0]),(2472,[tP 2 m0])],
  .divGuard 7016 7015 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .divGuard 7017 7016 5,
  .comb 7018 [(6821,[tN 0 (m1 1 1)]),(2472,[tP 1 (m2 0 1 2 1)])],
  .comb 7019 [(6824,[tN 0 m0]),(2472,[tN 0 (m1 0 1)])],
  .comb 7020 [(6820,[tN 0 (m1 1 1)]),(2472,[tN 1 (m3 0 1 2 1 3 1),tP 1 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 7021 [(6992,[tN 0 m0]),(2472,[tN 1 (m3 0 2 1 1 2 2),tP 2 (m3 0 1 1 2 2 2)])],
  .comb 7022 [(5113,[tN 0 (m1 1 1)]),(2472,[tN 1 (m1 2 1),tP 2 (m1 3 1)])],
  .comb 7023 [(6836,[tN 0 m0]),(2472,[tP 1 (m2 0 1 3 1)])],
  .comb 7024 [(6840,[tN 0 m0]),(2472,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 7025 [(6774,[tP 1 m0]),(7017,[tP 2 (m3 0 1 1 2 3 1),tN 0 (m2 0 1 3 1)])],
  .comb 7026 [(6776,[tP 1 m0]),(7017,[tP 1 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 7027 [(6997,[tP 1 m0]),(7017,[tP 1 (m2 1 2 2 1),tN 0 (m3 1 1 2 3 3 1),tN 0 (m2 2 4 3 1)])],
  .divGuard 7028 7027 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 7029 [(5085,[tP 1 m0]),(7017,[tN 0 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 7030 [(7022,[tP 1 m0]),(7017,[tP 1 (m2 1 2 2 1),tN 0 (m2 1 2 3 1)])],
  .comb 7031 [(5177,[tP 1 m0]),(7017,[tN 0 (m3 1 3 2 1 3 2),tN 0 (m2 1 3 3 1),tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 7032 [(5179,[tP 1 m0]),(7017,[tP 1 (m1 1 3),tP 1 (m2 1 2 2 1),tN 0 (m1 1 1),tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 7033 [(6956,[tP 1 m0]),(7017,[tP 1 (m3 0 1 1 3 2 2),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 7034 [(4480,[tP 1 m0]),(7017,[tP 1 (m2 0 1 3 1)])],
  .comb 7035 [(5675,[tP 1 m0]),(7017,[tN 1 (m3 0 2 1 3 3 1),tN 1 (m3 0 1 1 4 3 1),tN 0 (m2 0 1 1 1)])],
  .comb 7036 [(6837,[tP 1 m0]),(7017,[tP 1 (m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 7037 [(5108,[tP 1 m0]),(7017,[tN 0 (m2 0 1 2 1)])],
  .comb 7038 [(7024,[tP 1 m0]),(7017,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m3 0 2 2 3 3 1),tN 0 (m3 0 1 1 2 2 1),tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m3 0 1 2 4 3 1)])],
  .comb 7039 [(6845,[tP 1 m0]),(7017,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 7040 [(5103,[tP 1 m0]),(7017,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 7041 [(6847,[tP 1 m0]),(7017,[tN 0 (m2 0 1 1 2),tP 1 (m2 0 1 2 2)])],
  .divGuard 7042 7041 2,
  .comb 7043 [(6852,[tP 1 m0]),(7017,[tP 1 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 3 3 1),tP 2 (m4 0 1 1 2 2 2 3 2)])],
  .comb 7044 [(6855,[tP 1 m0]),(7017,[tP 2 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 7045 [(6893,[tP 1 m0]),(7017,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 7046 [(6894,[tP 1 m0]),(7017,[tN 0 (m3 0 1 1 3 3 1),tN 0 (m2 0 1 1 2)])],
  .comb 7047 [(6895,[tP 1 m0]),(7017,[tN 0 (m3 0 1 1 2 2 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 7048 [(7021,[tP 1 m0]),(7017,[tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 2 1 3 2 3 3 1),tP 1 (m3 0 2 1 3 2 2),tP 1 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 1 3 2),tP 4 (m3 0 2 1 2 3 3),tN 0 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 2 4 3 3),tP 1 (m3 0 2 2 3 3 4),tN 0 (m3 0 1 1 4 2 2),tP 1 (m4 0 1 1 3 2 1 3 2),tN 3 (m3 0 1 1 3 3 3),tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 4 3 3),tN 0 (m4 0 1 1 1 2 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 7049 [(3576,[tN 0 m0]),(3313,[tN 0 (m1 1 1)])],
  .divGuard 7050 7049 0,
  .divGuard 7051 7050 4,
  .divGuard 7052 7051 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 7053 [(6804,[tN 0 m0]),(3313,[tP 1 (m2 1 1 3 1)])],
  .comb 7054 [(6806,[tN 0 m0]),(3313,[tP 2 (m1 3 1)])],
  .divGuard 7055 7054 1,
  .divGuard 7056 7055 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

def stepChunk16 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55

theorem step16_ok : checkStepChunk bank (deg3Guards 1) stepChunk16 = true := by
  unfold stepChunk16 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
