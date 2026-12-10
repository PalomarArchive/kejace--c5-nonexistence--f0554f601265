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
  .divGuard 7815 7814 1,
  .comb 7816 [(7713,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1)]),(7776,[tP 1 (m3 0 1 1 2 3 1)]),(7777,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1)]),(7791,[tP 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .divGuard 7817 7816 0,
  .divGuard 7818 7817 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .divGuard 7819 7818 2,
  .divGuard 7820 7819 3,
  .divGuard 7821 7820 4,
  .divGuard 7822 7821 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7823 [(7714,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 2 2 5 3 2),tP 2 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 4),tP 1 (m4 0 2 1 1 2 4 3 2),tN 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 2 3 4)])],
  .divGuard 7824 7823 4,
  .divGuard 7825 7824 5,
  .comb 7826 [(7715,[tP 1 m0]),(7822,[tP 2 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 2),tN 1 (m4 0 2 1 1 2 4 3 2),tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 7827 7826 4,
  .divGuard 7828 7827 5,
  .comb 7829 [(7716,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .divGuard 7830 7829 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 7831 7830 5,
  .comb 7832 [(7717,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 2 3 3)])],
  .divGuard 7833 7832 4,
  .divGuard 7834 7833 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 7835 [(7719,[tP 1 m0]),(7822,[tN 0 (m4 0 6 1 3 2 6 3 3),tP 1 (m4 0 6 1 2 2 5 3 3),tP 1 (m4 0 5 1 6 2 8 3 5),tN 0 (m4 0 5 1 5 2 7 3 5),tN 0 (m4 0 5 1 4 2 6 3 3),tN 0 (m4 0 5 1 3 2 7 3 3),tP 1 (m4 0 5 1 3 2 5 3 3),tP 1 (m4 0 5 1 2 2 6 3 3),tP 2 (m4 0 4 1 8 2 4 3 2),tN 4 (m4 0 4 1 7 2 5 3 2),tN 1 (m4 0 4 1 7 2 3 3 2),tP 1 (m4 0 4 1 6 2 7 3 5),tP 4 (m4 0 4 1 6 2 6 3 2),tP 5 (m4 0 4 1 6 2 4 3 2),tN 0 (m4 0 4 1 5 2 7 3 2),tN 0 (m4 0 4 1 5 2 6 3 5),tN 0 (m4 0 4 1 5 2 5 3 4),tN 3 (m4 0 4 1 5 2 5 3 2),tP 1 (m4 0 4 1 5 2 4 3 5),tN 0 (m4 0 4 1 5 2 4 3 3),tP 1 (m4 0 4 1 4 2 6 3 2),tP 1 (m4 0 4 1 4 2 5 3 3),tP 1 (m4 0 4 1 4 2 4 3 4),tN 0 (m4 0 4 1 4 2 3 3 5),tP 1 (m4 0 4 1 4 2 3 3 3),tN 0 (m4 0 4 1 3 2 6 3 3),tP 1 (m4 0 4 1 3 2 5 3 2),tN 0 (m4 0 4 1 3 2 4 3 3),tP 1 (m4 0 4 1 2 2 5 3 3),tN 0 (m4 0 4 1 2 2 4 3 2),tN 1 (m4 0 3 1 11 2 6 3 4),tP 5 (m4 0 3 1 10 2 7 3 4),tP 2 (m4 0 3 1 10 2 5 3 4),tN 3 (m4 0 3 1 9 2 8 3 4),tN 4 (m4 0 3 1 9 2 6 3 4),tP 2 (m4 0 3 1 9 2 4 3 2),tP 1 (m4 0 3 1 8 2 9 3 4),tP 4 (m4 0 3 1 8 2 7 3 4),tN 0 (m4 0 3 1 8 2 6 3 7),tP 1 (m4 0 3 1 8 2 6 3 5),tP 1 (m4 0 3 1 8 2 5 3 6),tN 2 (m4 0 3 1 8 2 5 3 2),tN 1 (m4 0 3 1 8 2 3 3 2),tN 0 (m4 0 3 1 7 2 8 3 4),tN 1 (m4 0 3 1 7 2 7 3 5),tN 0 (m4 0 3 1 7 2 6 3 2),tP 1 (m4 0 3 1 7 2 5 3 7),tN 0 (m4 0 3 1 7 2 5 3 5),tN 0 (m4 0 3 1 7 2 4 3 6),tP 3 (m4 0 3 1 7 2 4 3 2),tP 1 (m4 0 3 1 6 2 8 3 5),tP 3 (m4 0 3 1 6 2 7 3 2),tP 2 (m4 0 3 1 6 2 6 3 5),tP 1 (m4 0 3 1 6 2 5 3 4),tP 1 (m4 0 3 1 6 2 5 3 2),tP 1 (m4 0 3 1 6 2 4 3 5),tN 0 (m4 0 3 1 6 2 4 3 3),tN 0 (m4 0 3 1 6 2 3 3 4),tN 0 (m4 0 3 1 5 2 8 3 2),tN 0 (m4 0 3 1 5 2 7 3 5),tN 2 (m4 0 3 1 5 2 6 3 2),tP 1 (m4 0 3 1 5 2 5 3 5),tP 1 (m4 0 3 1 5 2 5 3 3),tN 1 (m4 0 3 1 5 2 4 3 4),tN 0 (m4 0 3 1 5 2 3 3 5),tP 1 (m4 0 3 1 5 2 3 3 3),tP 1 (m4 0 3 1 5 2 2 3 4),tP 1 (m4 0 3 1 4 2 7 3 2),tP 1 (m4 0 3 1 4 2 6 3 3),tN 0 (m4 0 3 1 4 2 5 3 2),tN 0 (m4 0 3 1 4 2 4 3 5),tN 0 (m4 0 3 1 4 2 4 3 3),tP 1 (m4 0 3 1 4 2 3 3 4),tN 0 (m4 0 3 1 3 2 7 3 3),tP 1 (m4 0 3 1 3 2 6 3 2),tN 0 (m4 0 3 1 3 2 5 3 3),tP 1 (m4 0 3 1 2 2 6 3 3),tP 2 (m4 0 2 1 10 2 6 3 6),tP 2 (m4 0 2 1 10 2 3 3 3),tN 0 (m4 0 2 1 9 2 7 3 6),tN 1 (m4 0 2 1 9 2 5 3 6),tN 4 (m4 0 2 1 9 2 4 3 3),tN 1 (m4 0 2 1 9 2 2 3 3),tP 1 (m4 0 2 1 8 2 6 3 6),tN 1 (m4 0 2 1 8 2 6 3 2),tP 4 (m4 0 2 1 8 2 5 3 3),tP 5 (m4 0 2 1 8 2 3 3 3),tN 1 (m4 0 2 1 8 2 3 3 1),tP 5 (m4 0 2 1 7 2 7 3 2),tN 0 (m4 0 2 1 7 2 6 3 7),tN 0 (m4 0 2 1 7 2 6 3 3),tP 2 (m4 0 2 1 7 2 5 3 2),tN 3 (m4 0 2 1 7 2 4 3 3),tP 5 (m4 0 2 1 7 2 4 3 1),tP 1 (m4 0 2 1 7 2 3 3 6),tN 0 (m4 0 2 1 7 2 3 3 4),tN 0 (m4 0 2 1 7 2 2 3 5),tP 2 (m4 0 2 1 7 2 2 3 1),tN 3 (m4 0 2 1 6 2 8 3 2),tN 4 (m4 0 2 1 6 2 6 3 2),tP 1 (m4 0 2 1 6 2 5 3 7),tP 1 (m4 0 2 1 6 2 5 3 3),tN 3 (m4 0 2 1 6 2 5 3 1),tP 3 (m4 0 2 1 6 2 4 3 4),tN 4 (m4 0 2 1 6 2 3 3 1),tN 0 (m4 0 2 1 6 2 2 3 6),tP 1 (m4 0 2 1 6 2 2 3 4),tN 0 (m4 0 2 1 6 2 2 3 2),tP 1 (m4 0 2 1 6 2 1 3 5),tP 1 (m4 0 2 1 5 2 9 3 2),tP 4 (m4 0 2 1 5 2 7 3 2),tP 1 (m4 0 2 1 5 2 6 3 3),tP 1 (m4 0 2 1 5 2 6 3 1),tN 0 (m4 0 2 1 5 2 5 3 4),tP 4 (m4 0 2 1 5 2 4 3 1),tN 3 (m4 0 2 1 5 2 3 3 4),tP 3 (m4 0 2 1 5 2 3 3 2),tN 0 (m4 0 2 1 4 2 8 3 2),tN 1 (m4 0 2 1 4 2 7 3 3),tN 0 (m4 0 2 1 4 2 5 3 3),tN 0 (m4 0 2 1 4 2 5 3 1),tP 1 (m4 0 2 1 4 2 4 3 4),tN 1 (m4 0 2 1 4 2 4 3 2),tP 1 (m4 0 2 1 4 2 2 3 4),tN 2 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 3 2 8 3 3),tP 2 (m4 0 2 1 3 2 6 3 3),tP 1 (m4 0 2 1 3 2 5 3 2),tP 2 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 2 2 7 3 3),tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m3 0 2 2 4 3 2),tN 1 (m4 0 1 1 11 2 3 3 3),tP 5 (m4 0 1 1 10 2 4 3 3),tP 2 (m4 0 1 1 10 2 2 3 3),tN 3 (m4 0 1 1 9 2 5 3 3),tN 1 (m4 0 1 1 9 2 3 3 5),tN 4 (m4 0 1 1 9 2 3 3 3),tP 2 (m4 0 1 1 9 2 3 3 1),tP 1 (m4 0 1 1 8 2 6 3 3),tP 1 (m4 0 1 1 8 2 4 3 5),tP 4 (m4 0 1 1 8 2 4 3 3),tN 6 (m4 0 1 1 8 2 4 3 1),tN 0 (m4 0 1 1 8 2 3 3 6),tP 1 (m4 0 1 1 8 2 3 3 4),tP 3 (m4 0 1 1 8 2 2 3 5),tN 0 (m4 0 1 1 7 2 5 3 3),tP 9 (m4 0 1 1 7 2 5 3 1),tN 1 (m4 0 1 1 7 2 4 3 4),tN 0 (m4 0 1 1 7 2 3 3 5),tP 1 (m4 0 1 1 7 2 2 3 6),tN 0 (m4 0 1 1 7 2 2 3 4),tP 1 (m4 0 1 1 7 2 2 3 2),tN 0 (m4 0 1 1 7 2 1 3 5),tN 4 (m4 0 1 1 6 2 6 3 1),tP 1 (m4 0 1 1 6 2 5 3 4),tP 1 (m4 0 1 1 6 2 3 3 6),tP 3 (m4 0 1 1 6 2 3 3 4),tN 1 (m4 0 1 1 6 2 3 3 2),tP 1 (m4 0 1 1 5 2 7 3 1),tN 1 (m4 0 1 1 5 2 4 3 4),tP 3 (m4 0 1 1 5 2 4 3 2),tN 0 (m4 0 1 1 5 2 2 3 6),tN 0 (m4 0 1 1 5 2 2 3 2),tN 2 (m4 0 1 1 4 2 5 3 2),tP 1 (m4 0 1 1 4 2 3 3 2),tP 1 (m4 0 1 1 3 2 6 3 2),tP 2 (m3 1 10 2 3 3 5),tN 0 (m3 1 9 2 4 3 5),tN 1 (m3 1 9 2 2 3 5),tP 1 (m3 1 8 2 3 3 5),tN 0 (m3 1 7 2 3 3 6),tP 1 (m3 1 6 2 2 3 6),tP 2 (m3 1 6 2 1 3 1),tN 6 (m3 1 5 2 2 3 1),tP 9 (m3 1 4 2 3 3 1),tP 1 (m3 1 4 2 2 3 2),tP 1 (m2 1 4 3 2),tN 4 (m3 1 3 2 4 3 1),tN 0 (m3 1 3 2 3 3 2),tP 1 (m3 1 3 2 1 3 4),tN 1 (m3 1 3 2 1 3 2),tP 1 (m3 1 2 2 5 3 1),tN 0 (m3 1 2 2 2 3 4),tP 3 (m3 1 2 2 2 3 2),tN 2 (m3 1 1 2 3 3 2),tP 1 (m2 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .divGuard 7836 7835 1,
  .divGuard 7837 7836 2,
  .divGuard 7838 7837 4,
  .divGuard 7839 7838 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 7840 [(7720,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 5 2 5 3 4),tP 1 (m4 0 2 1 4 2 6 3 4),tN 0 (m4 0 2 1 4 2 4 3 4),tN 0 (m4 0 2 1 3 2 5 3 4),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m4 0 2 1 2 2 6 3 2),tP 2 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 5 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m3 1 5 2 2 3 3),tP 1 (m3 1 4 2 3 3 3),tN 0 (m3 1 4 2 1 3 3),tN 0 (m3 1 3 2 2 3 3),tN 0 (m3 1 2 2 1 3 1),tP 1 (m2 1 1 3 1)])],
  .divGuard 7841 7840 2,
  .divGuard 7842 7841 4,
  .divGuard 7843 7842 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 7844 [(7721,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 4 3 2),tP 1 (m3 0 2 1 1 3 2)])],
  .divGuard 7845 7844 4,
  .divGuard 7846 7845 5,
  .comb 7847 [(7723,[tP 1 m0]),(7822,[tP 1 (m4 0 4 1 7 2 3 3 2),tN 0 (m4 0 4 1 6 2 2 3 2),tN 0 (m4 0 4 1 3 2 7 3 2),tP 1 (m4 0 4 1 2 2 6 3 2),tN 0 (m4 0 3 1 10 2 5 3 4),tP 1 (m4 0 3 1 9 2 4 3 4),tP 1 (m4 0 3 1 8 2 3 3 2),tP 1 (m4 0 3 1 7 2 4 3 2),tN 0 (m4 0 3 1 7 2 2 3 2),tP 1 (m4 0 3 1 6 2 9 3 4),tN 0 (m4 0 3 1 6 2 3 3 2),tN 0 (m4 0 3 1 5 2 8 3 4),tN 0 (m4 0 3 1 4 2 7 3 2),tN 0 (m4 0 3 1 3 2 8 3 2),tP 1 (m4 0 3 1 3 2 6 3 2),tP 1 (m4 0 3 1 2 2 7 3 2),tP 1 (m4 0 2 1 9 2 2 3 3),tN 0 (m4 0 2 1 8 2 1 3 3),tN 0 (m4 0 2 1 7 2 5 3 2),tN 0 (m4 0 2 1 7 2 2 3 1),tP 1 (m4 0 2 1 6 2 8 3 4),tP 1 (m4 0 2 1 6 2 4 3 2),tP 1 (m4 0 2 1 6 2 3 3 1),tP 1 (m4 0 2 1 6 2 1 3 1),tN 0 (m4 0 2 1 5 2 7 3 4),tN 0 (m4 0 2 1 5 2 6 3 3),tP 1 (m4 0 2 1 5 2 5 3 2),tN 0 (m4 0 2 1 5 2 2 3 1),tN 0 (m4 0 2 1 4 2 6 3 2),tP 1 (m4 0 2 1 4 2 5 3 3),tN 0 (m4 0 2 1 4 2 4 3 2),tP 1 (m4 0 2 1 3 2 6 3 1),tP 1 (m4 0 2 1 3 2 5 3 2),tN 0 (m4 0 2 1 2 2 5 3 1),tN 0 (m4 0 1 1 10 2 2 3 3),tP 1 (m4 0 1 1 9 2 1 3 3),tP 1 (m4 0 1 1 8 2 2 3 1),tN 0 (m4 0 1 1 7 2 3 3 1),tP 1 (m4 0 1 1 6 2 6 3 3),tN 1 (m4 0 1 1 5 2 5 3 3),tN 0 (m4 0 1 1 4 2 6 3 1),tP 1 (m4 0 1 1 4 2 4 3 3),tP 1 (m3 0 1 1 4 3 1),tP 1 (m4 0 1 1 3 2 7 3 1),tN 0 (m4 0 1 1 3 2 1 3 1),tP 1 (m3 1 6 2 5 3 3),tN 0 (m3 1 5 2 4 3 3),tP 1 (m2 1 5 3 1),tN 0 (m3 1 4 2 3 3 1),tN 0 (m3 1 4 2 1 3 1),tP 1 (m3 1 2 2 3 3 1),tN 0 (m3 1 1 2 4 3 1),tP 1 (m2 2 5 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .divGuard 7848 7847 1,
  .divGuard 7849 7848 2,
  .divGuard 7850 7849 4,
  .divGuard 7851 7850 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 7852 [(7726,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 3 2 4 3 4),tN 0 (m4 0 2 1 2 2 3 3 4),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m3 0 1 1 1 3 3),tP 1 (m3 1 3 2 1 3 3),tN 0 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 3),tP 1 (m2 1 2 3 1)])],
  .divGuard 7853 7852 2,
  .divGuard 7854 7853 4,
  .divGuard 7855 7854 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 7856 [(7725,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 5 2 4 3 4),tP 1 (m4 0 2 1 4 2 3 3 4),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m3 0 1 1 3 3 3),tN 0 (m3 1 5 2 1 3 3),tP 1 (m2 1 4 3 3),tP 1 (m3 1 1 2 1 3 1),tN 0 (m1 3 1)])],
  .divGuard 7857 7856 2,
  .divGuard 7858 7857 4,
  .divGuard 7859 7858 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 7860 [(7728,[tP 1 m0]),(7822,[tN 0 (m3 0 2 1 3 2 4),tP 1 (m3 0 2 1 2 2 3),tN 0 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2),tP 1 (m2 1 3 2 2),tN 0 (m1 1 3),tP 1 (m2 1 2 2 1),tN 0 (m1 2 3)])],
  .divGuard 7861 7860 1,
  .divGuard 7862 7861 2,
  .divGuard 7863 7862 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .divGuard 7864 7863 5,
  .comb 7865 [(7730,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 5 2 5 3 5),tN 0 (m4 0 3 1 4 2 4 3 5),tN 0 (m4 0 3 1 3 2 3 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 6 2 5 3 5),tP 1 (m4 0 2 1 5 2 4 3 5),tP 1 (m4 0 2 1 4 2 3 3 3),tN 0 (m4 0 2 1 4 2 2 3 4),tN 0 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 3 2 1 3 4),tP 1 (m4 0 2 1 3 2 1 3 2),tN 0 (m3 0 2 1 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m2 0 2 3 2),tP 2 (m4 0 1 1 5 2 2 3 4),tN 1 (m4 0 1 1 4 2 1 3 4),tN 1 (m4 0 1 1 4 2 1 3 2),tP 2 (m3 0 1 1 3 3 2),tP 2 (m4 0 1 1 2 2 1 3 2),tN 1 (m3 0 1 1 1 3 2),tN 0 (m3 1 6 2 2 3 4),tP 1 (m3 1 5 2 1 3 4),tP 1 (m3 1 5 2 1 3 2),tN 0 (m2 1 4 3 2),tN 0 (m3 1 3 2 1 3 2),tP 1 (m2 1 2 3 2)])],
  .divGuard 7866 7865 2,
  .divGuard 7867 7866 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .divGuard 7868 7867 4,
  .divGuard 7869 7868 5,
  .comb 7870 [(7732,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 2 2 5 3 4),tP 1 (m4 0 2 1 2 2 5 3 2),tP 2 (m4 0 2 1 2 2 4 3 5),tN 1 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 6),tP 1 (m4 0 2 1 2 2 3 3 4),tP 1 (m4 0 2 1 1 2 4 3 4),tN 0 (m4 0 2 1 1 2 4 3 2),tN 1 (m4 0 2 1 1 2 3 3 5),tP 2 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 2 3 6),tN 0 (m4 0 2 1 1 2 2 3 4)])],
  .divGuard 7871 7870 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .divGuard 7872 7871 5,
  .comb 7873 [(7734,[tP 1 m0]),(7822,[tP 1 (m3 0 2 1 3 2 2),tN 0 (m3 0 2 1 2 2 3),tN 0 (m3 0 1 1 4 2 2),tP 2 (m3 0 1 1 2 2 2),tN 0 (m2 0 1 2 2),tP 1 (m2 1 4 2 3),tN 0 (m2 1 3 2 2),tN 0 (m2 1 2 2 3),tP 1 (m2 1 1 2 2),tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .divGuard 7874 7873 1,
  .divGuard 7875 7874 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .divGuard 7876 7875 4,
  .divGuard 7877 7876 5,
  .comb 7878 [(7735,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 4 2 5 3 4),tN 0 (m4 0 2 1 4 2 4 3 5),tN 0 (m4 0 2 1 3 2 4 3 4),tP 1 (m4 0 2 1 3 2 3 3 5),tN 0 (m4 0 2 1 2 2 5 3 2),tP 1 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 4),tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m3 0 1 1 2 3 4),tP 1 (m3 1 4 2 2 3 3),tN 0 (m3 1 4 2 1 3 4),tN 0 (m3 1 3 2 1 3 3),tP 1 (m2 1 3 3 4),tN 0 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 1 3 1),tN 0 (m2 1 1 3 2)])],
  .divGuard 7879 7878 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .divGuard 7880 7879 4,
  .divGuard 7881 7880 5,
  .comb 7882 [(7736,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 3 2 4 3 2),tN 0 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 4 3 2),tN 0 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1),tP 1 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .divGuard 7883 7882 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .divGuard 7884 7883 4,
  .divGuard 7885 7884 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 7886 [(7739,[tP 1 m0]),(7822,[tP 1 (m4 0 4 1 5 2 4 3 2),tN 0 (m4 0 4 1 5 2 3 3 3),tN 1 (m4 0 4 1 4 2 5 3 2),tP 2 (m4 0 4 1 4 2 4 3 3),tN 0 (m4 0 4 1 4 2 3 3 2),tP 1 (m4 0 4 1 4 2 2 3 3),tP 1 (m4 0 4 1 3 2 6 3 2),tN 0 (m4 0 4 1 3 2 5 3 3),tP 2 (m4 0 4 1 3 2 4 3 2),tN 1 (m4 0 4 1 3 2 3 3 3),tN 0 (m4 0 4 1 2 2 5 3 2),tP 1 (m4 0 4 1 2 2 4 3 3),tN 0 (m4 0 3 1 8 2 6 3 4),tP 1 (m4 0 3 1 8 2 5 3 5),tP 2 (m4 0 3 1 7 2 7 3 4),tN 1 (m4 0 3 1 7 2 6 3 5),tP 1 (m4 0 3 1 7 2 5 3 4),tN 0 (m4 0 3 1 7 2 4 3 5),tN 0 (m4 0 3 1 6 2 8 3 4),tP 1 (m4 0 3 1 6 2 7 3 5),tN 1 (m4 0 3 1 6 2 6 3 4),tP 2 (m4 0 3 1 6 2 5 3 5),tP 1 (m4 0 3 1 6 2 4 3 2),tN 0 (m4 0 3 1 6 2 3 3 3),tP 1 (m4 0 3 1 5 2 7 3 4),tN 0 (m4 0 3 1 5 2 6 3 5),tN 0 (m4 0 3 1 5 2 5 3 2),tP 1 (m4 0 3 1 5 2 4 3 3),tN 0 (m4 0 3 1 5 2 3 3 2),tP 1 (m4 0 3 1 5 2 2 3 3),tN 0 (m4 0 3 1 4 2 6 3 2),tP 1 (m4 0 3 1 4 2 5 3 3),tP 1 (m4 0 3 1 4 2 4 3 2),tN 0 (m4 0 3 1 4 2 3 3 3),tP 1 (m4 0 3 1 3 2 7 3 2),tN 0 (m4 0 3 1 3 2 6 3 3),tP 1 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 3 1 3 2 4 3 3),tN 0 (m4 0 3 1 2 2 6 3 2),tP 1 (m4 0 3 1 2 2 5 3 3),tP 1 (m4 0 2 1 7 2 6 3 6),tN 0 (m4 0 2 1 7 2 5 3 7),tP 1 (m4 0 2 1 7 2 3 3 3),tN 0 (m4 0 2 1 7 2 2 3 4),tN 0 (m4 0 2 1 6 2 5 3 6),tN 0 (m4 0 2 1 6 2 5 3 4),tP 1 (m4 0 2 1 6 2 4 3 7),tP 1 (m4 0 2 1 6 2 4 3 5),tN 1 (m4 0 2 1 6 2 4 3 3),tP 2 (m4 0 2 1 6 2 3 3 4),tN 0 (m4 0 2 1 6 2 2 3 3),tP 1 (m4 0 2 1 6 2 1 3 4),tN 0 (m4 0 2 1 5 2 6 3 4),tN 0 (m4 0 2 1 5 2 6 3 2),tP 1 (m4 0 2 1 5 2 5 3 5),tP 2 (m4 0 2 1 5 2 5 3 3),tN 0 (m4 0 2 1 5 2 3 3 5),tP 2 (m4 0 2 1 5 2 3 3 3),tN 0 (m4 0 2 1 5 2 3 3 1),tN 1 (m4 0 2 1 5 2 2 3 4),tP 1 (m4 0 2 1 5 2 2 3 2),tP 2 (m4 0 2 1 4 2 7 3 2),tN 1 (m4 0 2 1 4 2 6 3 3),tP 2 (m4 0 2 1 4 2 5 3 4),tP 1 (m4 0 2 1 4 2 5 3 2),tN 1 (m4 0 2 1 4 2 4 3 5),tN 1 (m4 0 2 1 4 2 4 3 3),tP 2 (m4 0 2 1 4 2 4 3 1),tP 1 (m4 0 2 1 4 2 3 3 4),tN 1 (m4 0 2 1 4 2 3 3 2),tP 1 (m4 0 2 1 4 2 2 3 1),tN 0 (m4 0 2 1 4 2 1 3 2),tN 0 (m4 0 2 1 3 2 8 3 2),tP 1 (m4 0 2 1 3 2 7 3 3),tN 1 (m4 0 2 1 3 2 6 3 2),tP 2 (m4 0 2 1 3 2 5 3 3),tN 0 (m4 0 2 1 3 2 5 3 1),tN 0 (m4 0 2 1 3 2 4 3 4),tP 1 (m4 0 2 1 3 2 4 3 2),tP 1 (m4 0 2 1 3 2 3 3 5),tN 1 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 7 3 2),tN 0 (m4 0 2 1 2 2 6 3 3),tP 1 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 8 2 3 3 3),tP 1 (m4 0 1 1 8 2 2 3 4),tP 2 (m4 0 1 1 7 2 4 3 3),tN 1 (m4 0 1 1 7 2 3 3 4),tP 1 (m4 0 1 1 7 2 2 3 3),tN 0 (m4 0 1 1 7 2 1 3 4),tN 0 (m4 0 1 1 6 2 5 3 3),tP 1 (m4 0 1 1 6 2 4 3 4),tN 0 (m4 0 1 1 6 2 3 3 5),tN 1 (m4 0 1 1 6 2 3 3 3),tP 1 (m4 0 1 1 6 2 3 3 1),tP 1 (m4 0 1 1 6 2 2 3 6),tP 2 (m4 0 1 1 6 2 2 3 4),tN 0 (m4 0 1 1 6 2 2 3 2),tP 1 (m4 0 1 1 5 2 4 3 3),tN 2 (m4 0 1 1 5 2 4 3 1),tN 0 (m4 0 1 1 5 2 3 3 4),tP 3 (m4 0 1 1 5 2 3 3 2),tP 1 (m4 0 1 1 5 2 2 3 5),tN 0 (m4 0 1 1 5 2 1 3 6),tP 3 (m4 0 1 1 4 2 5 3 1),tN 2 (m4 0 1 1 4 2 4 3 2),tN 0 (m4 0 1 1 3 2 6 3 1),tP 1 (m4 0 1 1 3 2 5 3 2),tP 1 (m3 1 7 2 3 3 5),tN 0 (m3 1 7 2 2 3 6),tN 0 (m3 1 6 2 2 3 5),tP 1 (m3 1 6 2 1 3 6),tP 1 (m3 1 3 2 1 3 1),tN 0 (m2 1 3 3 2),tN 2 (m3 1 2 2 2 3 1),tP 3 (m3 1 2 2 1 3 2),tP 3 (m3 1 1 2 3 3 1),tN 2 (m3 1 1 2 2 3 2),tN 0 (m2 2 4 3 1),tP 1 (m2 2 3 3 2)])],
  .divGuard 7887 7886 1,
  .divGuard 7888 7887 2,
  .divGuard 7889 7888 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .divGuard 7890 7889 5,
  .comb 7891 [(7741,[tP 1 m0]),(7822,[tP 1 (m3 0 1 1 5 2 2),tN 1 (m3 0 1 1 4 2 3),tP 1 (m3 0 1 1 3 2 4),tP 1 (m1 1 2),tN 1 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .divGuard 7892 7891 1,
  .divGuard 7893 7892 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .divGuard 7894 7893 4,
  .divGuard 7895 7894 5,
  .comb 7896 [(7742,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 3 2 4 3 4),tN 0 (m4 0 3 1 2 2 5 3 4),tN 0 (m4 0 3 1 2 2 3 3 4),tP 1 (m4 0 3 1 1 2 4 3 4),tP 2 (m4 0 2 1 3 2 5 3 4),tN 1 (m4 0 2 1 3 2 5 3 2),tN 1 (m4 0 2 1 2 2 6 3 4),tP 2 (m4 0 2 1 2 2 6 3 2),tN 1 (m4 0 2 1 2 2 4 3 4),tP 2 (m4 0 2 1 2 2 4 3 2),tP 2 (m4 0 2 1 1 2 5 3 4),tN 1 (m4 0 2 1 1 2 5 3 2),tN 0 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m3 0 1 1 2 3 3),tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .divGuard 7897 7896 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .divGuard 7898 7897 4,
  .divGuard 7899 7898 5,
  .comb 7900 [(7743,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 5 2 5 3 4),tN 0 (m4 0 3 1 4 2 4 3 4),tP 1 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 3 1 3 2 3 3 2),tN 0 (m4 0 3 1 2 2 4 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 2 1 6 2 5 3 4),tP 1 (m4 0 2 1 5 2 4 3 4),tN 0 (m4 0 2 1 4 2 5 3 2),tP 1 (m4 0 2 1 4 2 3 3 2),tN 0 (m4 0 2 1 4 2 2 3 3),tP 1 (m4 0 2 1 3 2 4 3 2),tN 0 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 3),tP 1 (m4 0 2 1 3 2 1 3 1),tN 0 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m2 0 2 3 1),tP 2 (m4 0 1 1 5 2 2 3 3),tN 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 6 2 2 3 3),tP 1 (m3 1 5 2 1 3 3),tN 0 (m3 1 5 2 1 3 1),tN 0 (m3 1 4 2 2 3 1),tP 1 (m2 1 4 3 1),tP 2 (m3 1 3 2 1 3 1),tN 0 (m2 1 2 3 1)])],
  .divGuard 7901 7900 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .divGuard 7902 7901 2,
  .divGuard 7903 7902 2,
  .divGuard 7904 7903 4,
  .divGuard 7905 7904 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 7906 [(7744,[tP 1 m0]),(7822,[tP 1 (m4 0 4 1 2 2 5 3 2),tN 0 (m4 0 4 1 1 2 4 3 2),tN 0 (m4 0 3 1 3 2 5 3 2),tP 1 (m4 0 3 1 2 2 4 3 2),tN 1 (m4 0 3 1 2 2 1 3 1),tP 2 (m3 0 3 1 1 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m3 0 2 1 2 3 1),tP 2 (m4 0 2 1 1 2 1 3 1),tN 0 (m2 0 2 3 1),tP 2 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tN 1 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 5 2 1 3 1),tP 1 (m2 1 4 3 1),tN 0 (m3 1 3 2 1 3 1),tP 1 (m2 1 2 3 1)])],
  .divGuard 7907 7906 0,
  .divGuard 7908 7907 2,
  .divGuard 7909 7908 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .divGuard 7910 7909 4,
  .divGuard 7911 7910 5,
  .comb 7912 [(7745,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 5 2 4 3 4),tN 0 (m4 0 3 1 4 2 3 3 4),tN 0 (m4 0 3 1 2 2 5 3 2),tP 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m4 0 2 1 4 2 6 3 4),tN 0 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 3 2 5 3 4),tP 1 (m3 0 2 1 3 3 3),tP 1 (m4 0 2 1 2 2 6 3 2),tN 0 (m4 0 2 1 1 2 5 3 2),tP 1 (m4 0 1 1 5 2 1 3 3),tN 0 (m3 0 1 1 4 3 3),tP 1 (m4 0 1 1 3 2 3 3 3),tN 0 (m4 0 1 1 3 2 1 3 1),tN 0 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 4 2 3 3 3),tP 1 (m3 1 3 2 2 3 3)])],
  .divGuard 7913 7912 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .divGuard 7914 7913 4,
  .divGuard 7915 7914 5,
  .comb 7916 [(7746,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 4 2 4 3 5),tN 0 (m4 0 2 1 3 2 3 3 5),tP 1 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 4),tN 0 (m4 0 2 1 1 2 4 3 2),tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 2 1 1 3 4),tN 0 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 1 2 3 4),tP 1 (m3 1 4 2 1 3 4),tN 0 (m2 1 3 3 4),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 1 3 2)])],
  .divGuard 7917 7916 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .divGuard 7918 7917 5,
  .comb 7919 [(7747,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 4 2 4 3 4),tP 1 (m4 0 2 1 3 2 3 3 4),tP 1 (m4 0 2 1 2 2 4 3 2),tN 0 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 2 1 1 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m3 0 1 1 2 3 3),tN 0 (m3 1 4 2 1 3 3),tP 1 (m2 1 3 3 3),tP 1 (m3 1 2 2 1 3 1),tN 0 (m2 1 1 3 1)])],
  .divGuard 7920 7919 2,
  .divGuard 7921 7920 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .divGuard 7922 7921 5,
  .comb 7923 [(7748,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 2 2 3 3 4),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 2 1 1 2 2 3 4),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 1 3 2)])],
  .divGuard 7924 7923 2,
  .divGuard 7925 7924 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .divGuard 7926 7925 5,
  .comb 7927 [(7749,[tP 1 m0]),(7822,[tP 1 (m4 0 2 1 2 2 1 3 4),tN 0 (m3 0 2 1 1 3 4),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 1 3 2)])],
  .divGuard 7928 7927 4,
  .divGuard 7929 7928 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 7930 [(7750,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 3 2 4 3 5),tN 0 (m4 0 3 1 2 2 3 3 5),tN 0 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 2 1 2 2 1 3 4),tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m3 0 2 1 1 3 4),tP 1 (m4 0 1 1 3 2 1 3 4),tN 0 (m3 0 1 1 2 3 4)])],
  .divGuard 7931 7930 2,
  .divGuard 7932 7931 4,
  .divGuard 7933 7932 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 7934 [(7751,[tP 1 m0]),(7822,[tP 1 (m4 0 3 1 2 2 4 3 3),tN 0 (m4 0 3 1 1 2 3 3 3),tN 0 (m4 0 2 1 5 2 4 3 5),tP 1 (m4 0 2 1 4 2 3 3 5),tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m2 0 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 4),tN 0 (m3 0 1 1 3 3 4),tP 1 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 1 3 2),tN 0 (m3 1 5 2 1 3 4),tP 1 (m2 1 4 3 4)])],
  .divGuard 7935 7934 2,
  .divGuard 7936 7935 4,
  .divGuard 7937 7936 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 7938 [(7724,[tP 1 m0]),(7822,[tN 0 (m4 0 4 1 3 2 4 3 4),tP 1 (m4 0 4 1 2 2 3 3 4),tP 1 (m4 0 3 1 4 2 4 3 4),tN 0 (m4 0 3 1 3 2 3 3 4),tP 1 (m4 0 3 1 2 2 4 3 2),tN 0 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 2 2 1 3 3),tN 0 (m4 0 3 1 1 2 3 3 2),tP 1 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 3 1 1 3 3),tN 1 (m4 0 2 1 3 2 1 3 3),tP 2 (m3 0 2 1 2 3 3),tP 1 (m4 0 1 1 4 2 1 3 3),tN 0 (m3 0 1 1 3 3 3),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 1 3 2 1 3 1),tP 1 (m2 1 2 3 1)])],
  .divGuard 7939 7938 2,
  .divGuard 7940 7939 4,
  .divGuard 7941 7940 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 7942 [(7729,[tP 1 m0]),(7822,[tN 0 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 0 1 3 1),tN 0 (m3 1 2 2 1 3 1),tP 1 (m2 1 1 3 1)])],
  .divGuard 7943 7942 2,
  .divGuard 7944 7943 4,
  .divGuard 7945 7944 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 7946 [(7754,[tP 1 m0]),(7822,[tN 0 (m4 0 3 1 6 2 5 3 5),tP 1 (m4 0 3 1 5 2 4 3 5),tP 1 (m4 0 3 1 4 2 3 3 3),tN 0 (m4 0 3 1 3 2 2 3 3),tP 1 (m4 0 3 1 2 2 5 3 3),tN 0 (m4 0 3 1 1 2 4 3 3),tP 1 (m4 0 2 1 7 2 5 3 5),tN 0 (m4 0 2 1 6 2 4 3 5),tN 1 (m4 0 2 1 5 2 5 3 3),tN 0 (m4 0 2 1 5 2 3 3 3),tP 1 (m4 0 2 1 5 2 2 3 4),tP 2 (m4 0 2 1 4 2 6 3 3),tP 2 (m4 0 2 1 4 2 4 3 3),tP 1 (m4 0 2 1 4 2 2 3 3),tN 0 (m4 0 2 1 4 2 1 3 4),tN 0 (m4 0 2 1 4 2 1 3 2),tN 0 (m4 0 2 1 3 2 5 3 3),tP 1 (m3 0 2 1 3 3 2),tN 1 (m4 0 2 1 2 2 6 3 3),tN 0 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 5 3 3),tN 0 (m3 0 2 1 1 3 2),tN 1 (m4 0 1 1 6 2 2 3 4),tP 2 (m4 0 1 1 5 2 1 3 4),tP 2 (m4 0 1 1 5 2 1 3 2),tP 2 (m4 0 1 1 4 2 2 3 2),tN 1 (m3 0 1 1 4 3 2),tN 1 (m4 0 1 1 3 2 3 3 2),tN 3 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tP 2 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 7 2 2 3 4),tN 0 (m3 1 6 2 1 3 4),tN 0 (m3 1 6 2 1 3 2),tN 1 (m3 1 5 2 2 3 2),tP 1 (m2 1 5 3 2),tP 2 (m3 1 4 2 3 3 2),tP 3 (m3 1 4 2 1 3 2),tN 0 (m3 1 3 2 2 3 2),tN 0 (m2 1 3 3 2),tN 0 (m3 1 2 2 1 3 2)])],
  .divGuard 7947 7946 2,
  .divGuard 7948 7947 2,
  .divGuard 7949 7948 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .divGuard 7950 7949 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 7951 [(7758,[tP 1 m0]),(7822,[tP 1 (m4 0 4 1 5 2 5 3 3),tN 0 (m4 0 4 1 5 2 4 3 2),tN 1 (m4 0 4 1 4 2 6 3 3),tP 2 (m4 0 4 1 4 2 5 3 2),tN 0 (m4 0 4 1 4 2 4 3 3),tP 1 (m4 0 4 1 4 2 3 3 2),tP 1 (m4 0 4 1 3 2 7 3 3),tN 0 (m4 0 4 1 3 2 6 3 2),tP 2 (m4 0 4 1 3 2 5 3 3),tN 1 (m4 0 4 1 3 2 4 3 2),tN 0 (m4 0 4 1 2 2 6 3 3),tP 1 (m4 0 4 1 2 2 5 3 2),tN 0 (m4 0 3 1 8 2 7 3 5),tP 1 (m4 0 3 1 8 2 6 3 4),tP 2 (m4 0 3 1 7 2 8 3 5),tN 1 (m4 0 3 1 7 2 7 3 4),tP 1 (m4 0 3 1 7 2 6 3 5),tN 0 (m4 0 3 1 7 2 5 3 4),tN 0 (m4 0 3 1 6 2 9 3 5),tP 1 (m4 0 3 1 6 2 8 3 4),tN 1 (m4 0 3 1 6 2 7 3 5),tP 2 (m4 0 3 1 6 2 6 3 4),tP 1 (m4 0 3 1 6 2 5 3 3),tN 0 (m4 0 3 1 6 2 4 3 2),tP 1 (m4 0 3 1 5 2 8 3 5),tN 0 (m4 0 3 1 5 2 7 3 4),tN 0 (m4 0 3 1 5 2 6 3 3),tP 1 (m4 0 3 1 5 2 5 3 2),tN 0 (m4 0 3 1 5 2 4 3 3),tP 1 (m4 0 3 1 5 2 3 3 2),tN 0 (m4 0 3 1 4 2 7 3 3),tP 1 (m4 0 3 1 4 2 6 3 2),tP 1 (m4 0 3 1 4 2 5 3 3),tN 0 (m4 0 3 1 4 2 4 3 2),tP 1 (m4 0 3 1 3 2 8 3 3),tN 0 (m4 0 3 1 3 2 7 3 2),tP 1 (m4 0 3 1 3 2 6 3 3),tN 0 (m4 0 3 1 3 2 5 3 2),tN 0 (m4 0 3 1 2 2 7 3 3),tP 1 (m4 0 3 1 2 2 6 3 2),tN 0 (m4 0 2 1 8 2 6 3 5),tP 1 (m4 0 2 1 8 2 5 3 4),tP 2 (m4 0 2 1 7 2 7 3 5),tN 1 (m4 0 2 1 7 2 6 3 4),tP 1 (m4 0 2 1 7 2 5 3 5),tN 0 (m4 0 2 1 7 2 3 3 3),tN 0 (m4 0 2 1 6 2 8 3 5),tP 1 (m4 0 2 1 6 2 7 3 4),tN 1 (m4 0 2 1 6 2 6 3 5),tP 3 (m4 0 2 1 6 2 4 3 3),tN 0 (m4 0 2 1 6 2 3 3 4),tN 0 (m4 0 2 1 6 2 3 3 2),tP 1 (m4 0 2 1 6 2 2 3 3),tP 1 (m4 0 2 1 5 2 7 3 5),tN 2 (m4 0 2 1 5 2 5 3 3),tP 2 (m4 0 2 1 5 2 4 3 4),tP 1 (m4 0 2 1 5 2 4 3 2),tN 2 (m4 0 2 1 5 2 3 3 3),tP 1 (m4 0 2 1 5 2 3 3 1),tP 1 (m4 0 2 1 5 2 2 3 2),tP 1 (m4 0 2 1 4 2 6 3 3),tN 0 (m4 0 2 1 4 2 5 3 4),tP 1 (m4 0 2 1 4 2 5 3 2),tP 3 (m4 0 2 1 4 2 4 3 3),tN 1 (m4 0 2 1 4 2 4 3 1),tN 0 (m4 0 2 1 4 2 3 3 2),tN 0 (m4 0 2 1 4 2 2 3 1),tN 0 (m4 0 2 1 3 2 6 3 2),tN 0 (m4 0 2 1 3 2 5 3 3),tP 1 (m4 0 2 1 3 2 5 3 1),tN 0 (m4 0 2 1 3 2 4 3 2),tP 2 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 1 1 8 2 4 3 4),tP 1 (m4 0 1 1 8 2 3 3 3),tP 2 (m4 0 1 1 7 2 5 3 4),tN 1 (m4 0 1 1 7 2 4 3 3),tP 2 (m4 0 1 1 7 2 3 3 4),tN 1 (m4 0 1 1 7 2 2 3 3),tN 0 (m4 0 1 1 6 2 6 3 4),tP 1 (m4 0 1 1 6 2 5 3 3),tN 3 (m4 0 1 1 6 2 4 3 4),tP 1 (m4 0 1 1 6 2 4 3 2),tP 4 (m4 0 1 1 6 2 3 3 3),tN 0 (m4 0 1 1 6 2 3 3 1),tN 0 (m4 0 1 1 6 2 2 3 4),tP 1 (m4 0 1 1 6 2 1 3 3),tP 2 (m4 0 1 1 5 2 5 3 4),tN 2 (m4 0 1 1 5 2 5 3 2),tN 1 (m4 0 1 1 5 2 4 3 3),tP 3 (m4 0 1 1 5 2 4 3 1),tP 2 (m4 0 1 1 5 2 3 3 4),tN 1 (m4 0 1 1 5 2 2 3 3),tP 3 (m4 0 1 1 4 2 6 3 2),tN 2 (m4 0 1 1 4 2 5 3 1),tN 0 (m4 0 1 1 4 2 4 3 4),tP 1 (m4 0 1 1 4 2 3 3 3),tN 0 (m4 0 1 1 3 2 7 3 2),tP 1 (m4 0 1 1 3 2 6 3 1),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 8 2 3 3 4),tP 1 (m3 1 8 2 2 3 3),tP 2 (m3 1 7 2 4 3 4),tN 1 (m3 1 7 2 3 3 3),tP 1 (m3 1 7 2 2 3 4),tN 0 (m3 1 7 2 1 3 3),tN 0 (m3 1 6 2 5 3 4),tP 1 (m3 1 6 2 4 3 3),tN 1 (m3 1 6 2 3 3 4),tP 2 (m3 1 6 2 2 3 3),tP 1 (m3 1 6 2 1 3 2),tN 0 (m2 1 6 3 1),tP 1 (m3 1 5 2 4 3 4),tN 0 (m3 1 5 2 3 3 3),tN 1 (m3 1 5 2 2 3 2),tP 2 (m3 1 5 2 1 3 1),tP 1 (m3 1 4 2 3 3 2),tN 0 (m3 1 4 2 2 3 1),tN 0 (m3 1 4 2 1 3 2),tP 1 (m2 1 4 3 1),tP 3 (m3 1 3 2 2 3 2),tN 2 (m3 1 3 2 1 3 1),tN 3 (m3 1 2 2 3 3 2),tP 4 (m3 1 2 2 2 3 1),tP 3 (m3 1 1 2 4 3 2),tN 2 (m3 1 1 2 3 3 1),tN 0 (m2 2 5 3 2),tP 1 (m2 2 4 3 1)])],
  .divGuard 7952 7951 1,
  .divGuard 7953 7952 2,
  .divGuard 7954 7953 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .divGuard 7955 7954 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

def stepChunk27 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37

theorem step27_ok : checkStepChunk bank (deg3Guards 1) stepChunk27 = true := by
  unfold stepChunk27 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
