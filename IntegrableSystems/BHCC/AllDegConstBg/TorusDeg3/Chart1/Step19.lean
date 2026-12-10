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
  .comb 7594 [(7571,[tN 0 (m3 0 1 1 1 2 1)]),(7489,[tN 1 (m4 0 2 1 5 2 2 3 2),tP 1 (m4 0 2 1 4 2 3 3 2),tP 1 (m3 0 2 2 2 3 1),tN 0 (m1 3 1)])],
  .comb 7595 [(7493,[tN 0 (m1 1 1)]),(7489,[tN 0 (m4 0 2 1 3 2 2 3 3),tN 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 2 2 1 3 5),tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 2 3 3),tN 0 (m3 0 2 2 2 3 2),tN 0 (m2 0 2 3 2),tN 0 (m3 1 1 2 1 3 2),tN 0 (m1 3 2)])],
  .comb 7596 [(7575,[tN 0 (m1 1 1)]),(7489,[tN 0 (m4 0 2 1 3 2 2 3 2),tP 2 (m3 0 2 1 3 3 2),tN 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m3 0 2 1 2 2 3),tP 2 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 2 1 2 2 1 3 4),tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m2 0 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 7597 [(7576,[tN 0 m0]),(7489,[tN 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7598 [(7577,[tN 0 m0]),(7489,[tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])],
  .comb 7599 [(7578,[tN 0 (m1 1 1)]),(7489,[tN 3 (m4 0 3 1 5 2 1 3 4),tP 2 (m4 0 3 1 4 2 2 3 4),tP 4 (m4 0 2 1 6 2 1 3 4),tN 1 (m4 0 2 1 5 2 2 3 4),tP 2 (m3 0 1 2 2 3 2),tN 1 (m3 1 1 2 2 3 2)])],
  .comb 7600 [(7579,[tP 1 m0]),(7504,[tP 1 (m2 1 1 3 2)])],
  .comb 7601 [(7507,[tP 1 (m1 2 1)]),(7504,[tP 1 (m1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7602 [(7597,[tP 1 m0]),(7504,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 7603 [(7596,[tP 1 (m2 2 1 3 1)]),(7504,[tP 1 (m2 0 2 1 2),tN 0 (m3 0 1 1 2 3 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 7604 [(7593,[tP 1 (m2 2 1 3 1)]),(7504,[tP 1 (m1 1 2),tN 1 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 7605 [(7552,[tP 1 (m2 2 2 3 1)]),(7504,[tN 0 (m2 0 1 1 1),tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 7606 [(7584,[tP 1 m0]),(7504,[tP 1 (m2 1 3 2 1)])],
  .comb 7607 [(7590,[tP 1 m0]),(7504,[tP 1 (m1 1 2)])],
  .comb 7608 [(7591,[tP 1 (m2 2 1 3 1)]),(7504,[tP 1 (m2 0 1 1 2),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 7609 [(7565,[tP 1 (m2 2 1 3 1)]),(7504,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 7610 [(7567,[tP 1 (m1 2 1)]),(7504,[tN 0 (m1 1 2)])],
  .comb 7611 [(7592,[tP 1 (m1 2 1)]),(7504,[tN 0 (m2 0 1 1 1)])],
  .comb 7612 [(7589,[tP 1 (m1 2 1)]),(7480,[tN 0 (m2 1 1 3 1)])],
  .comb 7613 [(7604,[tP 1 (m1 1 2)]),(7610,[tP 1 (m3 1 4 2 1 3 3),tN 1 (m3 1 3 2 2 3 3),tP 1 (m3 1 2 2 3 3 3),tP 1 (m1 1 2),tN 1 (m2 1 1 2 1),tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .divGuard 7614 7613 2,
  .comb 7615 [(7594,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m2 0 4 2 3),tP 2 (m4 0 2 1 7 2 2 3 2),tN 4 (m4 0 2 1 6 2 3 3 2),tP 4 (m4 0 2 1 5 2 4 3 2),tN 0 (m4 0 2 1 4 2 5 3 2),tN 0 (m4 0 2 1 2 2 2 3 1),tP 2 (m4 0 2 1 1 2 3 3 1),tN 0 (m3 0 2 2 4 3 1),tP 1 (m2 1 2 3 1),tN 1 (m3 1 1 2 1 3 1),tP 1 (m2 2 2 3 1)])],
  .comb 7616 [(7600,[tP 1 (m1 1 3)]),(7610,[tN 0 (m2 0 2 2 2),tN 1 (m3 1 7 2 1 3 2),tP 5 (m3 1 6 2 2 3 2),tN 3 (m3 1 5 2 3 3 2),tP 1 (m3 1 4 2 4 3 2),tP 1 (m3 1 4 2 1 3 3),tN 1 (m3 1 3 2 2 3 3),tP 1 (m3 1 2 2 3 3 3),tP 1 (m2 1 2 3 2)])],
  .comb 7617 [(7503,[tP 1 (m1 1 4)]),(7610,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 7618 [(7601,[tP 1 (m1 1 3)]),(7610,[tP 1 (m1 1 4),tN 0 (m1 2 4)])],
  .divGuard 7619 7618 2,
  .comb 7620 [(7603,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m2 0 3 1 2),tP 1 (m4 0 2 1 5 2 3 3 3),tN 1 (m4 0 2 1 5 2 1 3 3),tN 0 (m4 0 2 1 4 2 4 3 1),tN 1 (m4 0 2 1 4 2 3 3 2),tN 0 (m4 0 2 1 4 2 2 3 5),tP 4 (m4 0 2 1 4 2 2 3 3),tN 2 (m4 0 2 1 3 2 5 3 3),tP 2 (m4 0 2 1 3 2 5 3 1),tP 4 (m4 0 2 1 3 2 4 3 2),tP 2 (m4 0 2 1 3 2 3 3 5),tN 2 (m4 0 2 1 3 2 3 3 3),tP 2 (m4 0 2 1 2 2 6 3 3),tN 0 (m4 0 2 1 2 2 6 3 1),tN 1 (m4 0 2 1 2 2 5 3 2),tN 0 (m4 0 2 1 2 2 4 3 5),tP 2 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 5 3 3),tN 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 1 1 2 2),tP 1 (m3 0 2 2 3 3 2),tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 1 3 2 2 3 2),tN 1 (m3 1 2 2 3 3 2),tP 1 (m3 1 1 2 4 3 2)])],
  .divGuard 7621 7620 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 7622 [(7602,[tP 1 (m1 1 1)]),(7610,[tP 2 (m4 0 1 1 3 2 1 3 1),tN 3 (m4 0 1 1 2 2 2 3 1),tP 2 (m4 0 1 1 1 2 3 3 1),tP 1 (m2 0 1 2 1)])],
  .comb 7623 [(7598,[tP 1 (m1 1 1)]),(7610,[tP 2 (m4 0 1 1 3 2 2 3 1),tN 2 (m4 0 1 1 2 2 3 3 1),tP 1 (m3 0 1 2 5 3 1)])],
  .comb 7624 [(7580,[tP 1 (m1 1 1)]),(7610,[tN 1 (m3 1 2 2 1 3 1),tP 2 (m2 1 2 3 2),tP 4 (m3 1 1 2 2 3 1),tN 3 (m3 1 1 2 1 3 2),tN 1 (m2 2 3 3 1),tP 2 (m2 2 2 3 2)])],
  .comb 7625 [(7599,[tP 1 (m2 0 1 1 2)]),(7610,[tP 4 (m4 0 3 1 7 2 1 3 4),tN 9 (m4 0 3 1 6 2 2 3 4),tP 8 (m4 0 3 1 5 2 3 3 4),tN 1 (m4 0 3 1 4 2 4 3 4),tN 3 (m4 0 2 1 8 2 1 3 4),tP 10 (m4 0 2 1 7 2 2 3 4),tN 7 (m4 0 2 1 6 2 3 3 4),tP 2 (m4 0 2 1 5 2 4 3 4),tN 1 (m4 0 1 1 2 2 2 3 2),tP 4 (m4 0 1 1 1 2 3 3 2),tN 1 (m3 0 1 2 4 3 2),tP 2 (m3 1 3 2 2 3 2),tN 3 (m3 1 2 2 3 3 2),tP 2 (m3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 7626 [(7582,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m3 1 2 2 1 3 1),tN 0 (m1 1 2),tN 1 (m3 1 1 2 2 3 1),tP 2 (m2 1 1 2 1),tP 1 (m2 2 3 3 1),tN 0 (m1 2 2)])],
  .comb 7627 [(7583,[tP 1 (m1 1 2)]),(7610,[tN 1 (m2 1 3 3 4),tP 3 (m3 1 2 2 1 3 4),tP 1 (m2 1 2 3 5),tN 1 (m3 1 1 2 1 3 5),tN 0 (m2 2 3 3 4),tP 1 (m2 2 2 3 5)])],
  .comb 7628 [(7605,[tP 1 (m2 0 1 1 4)]),(7610,[tN 0 (m2 0 2 1 3),tN 0 (m2 0 1 1 4),tN 0 (m3 0 1 2 2 3 2),tN 0 (m3 1 1 2 2 3 2)])],
  .divGuard 7629 7628 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

def stepChunk19 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8

theorem step19_ok : checkStepChunk bank (deg3Guards 1) stepChunk19 = true := by
  unfold stepChunk19 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
