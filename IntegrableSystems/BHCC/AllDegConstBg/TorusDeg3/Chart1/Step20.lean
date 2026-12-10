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
  .comb 7630 [(7606,[tP 1 (m1 1 3)]),(7610,[tN 0 (m2 0 2 2 3),tN 1 (m3 1 7 2 2 3 2),tP 5 (m3 1 6 2 3 3 2),tN 3 (m3 1 5 2 4 3 2),tP 1 (m3 1 4 2 5 3 2),tP 1 (m2 1 4 2 1)])],
  .comb 7631 [(7586,[tP 1 (m1 1 1)]),(7610,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2),tN 1 (m3 1 1 2 2 3 1),tN 1 (m3 1 1 2 1 3 2),tP 1 (m2 2 3 3 1),tP 1 (m2 2 2 3 2)])],
  .comb 7632 [(7581,[tP 1 (m1 1 3)]),(7610,[tP 1 (m4 0 1 1 4 2 1 3 2),tN 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tN 0 (m2 0 1 2 1)])],
  .comb 7633 [(7585,[tP 1 (m1 1 4)]),(7610,[tP 2 (m2 1 5 3 2),tN 3 (m3 1 4 2 1 3 2),tP 1 (m2 1 4 3 3),tP 2 (m3 1 3 2 2 3 2),tN 1 (m3 1 3 2 1 3 3),tP 1 (m3 1 2 2 2 3 3),tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7634 [(7587,[tP 1 (m2 0 1 1 3)]),(7610,[tP 1 (m4 0 2 1 6 2 2 3 2),tP 1 (m4 0 2 1 5 2 3 3 2),tN 0 (m3 0 2 1 5 2 3),tN 0 (m4 0 2 1 5 2 2 3 1),tN 0 (m4 0 2 1 5 2 1 3 4),tP 2 (m3 0 2 1 5 3 1),tN 2 (m4 0 2 1 4 2 4 3 2),tP 1 (m3 0 2 1 4 2 4),tP 1 (m4 0 2 1 4 2 3 3 1),tP 1 (m4 0 2 1 4 2 2 3 4),tN 0 (m4 0 2 1 4 2 2 3 2),tN 2 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 5 3 2),tP 1 (m3 0 2 1 3 2 5),tP 1 (m4 0 2 1 3 2 4 3 1),tP 1 (m4 0 2 1 3 2 3 3 4),tP 1 (m4 0 2 1 3 2 3 3 2),tP 2 (m4 0 2 1 2 2 6 3 2),tN 0 (m3 0 2 1 2 2 6),tN 0 (m4 0 2 1 2 2 5 3 1),tN 0 (m4 0 2 1 2 2 4 3 4),tP 1 (m4 0 2 1 2 2 4 3 2),tP 1 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 1 2 5 3 2),tN 0 (m1 0 2),tP 1 (m3 1 4 2 1 3 1),tN 0 (m3 1 3 2 2 3 1),tN 0 (m3 1 2 2 3 3 1),tP 1 (m3 1 1 2 4 3 1)])],
  .comb 7635 [(7588,[tP 1 (m2 0 1 1 2)]),(7610,[tN 0 (m2 1 2 3 1),tP 2 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1)])],
  .comb 7636 [(7612,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m4 0 2 1 4 2 2 3 2),tN 1 (m4 0 2 1 3 2 3 3 2),tP 1 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 2 2 4 3 2),tN 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 1 2 4 3 3),tP 1 (m3 1 2 2 1 3 1),tN 1 (m3 1 1 2 2 3 1),tP 1 (m2 2 3 3 1)])],
  .comb 7637 [(7607,[tP 1 (m1 1 2)]),(7610,[tN 0 (m4 0 2 1 2 2 1 3 1),tP 2 (m4 0 2 1 1 2 2 3 1),tN 0 (m3 0 2 2 3 3 1),tN 1 (m4 0 1 1 8 2 1 3 2),tP 5 (m4 0 1 1 7 2 2 3 2),tN 3 (m4 0 1 1 6 2 3 3 2),tP 1 (m4 0 1 1 5 2 4 3 2),tN 0 (m4 0 1 1 3 2 1 3 1),tP 2 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1),tN 1 (m3 1 9 2 1 3 2),tP 5 (m3 1 8 2 2 3 2),tN 3 (m3 1 7 2 3 3 2),tP 1 (m3 1 6 2 4 3 2),tP 1 (m3 1 4 2 1 3 1),tN 1 (m3 1 3 2 2 3 1),tP 1 (m3 1 2 2 3 3 1),tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7638 [(7608,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m2 0 2 1 2),tP 1 (m4 0 2 1 1 2 2 3 1),tP 2 (m4 0 1 1 5 2 2 3 2),tN 2 (m4 0 1 1 4 2 3 3 2),tP 1 (m4 0 1 1 2 2 5 3 2),tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 1 1 2 2 3 1),tP 1 (m2 2 2 3 2)])],
  .divGuard 7639 7638 2,
  .comb 7640 [(7609,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 2 3 1),tP 1 (m2 2 4 3 1),tP 1 (m2 2 3 3 2)])],
  .divGuard 7641 7640 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 7642 7641 2,
  .comb 7643 [(7611,[tP 1 (m2 0 1 1 2)]),(7610,[tP 1 (m4 0 2 1 5 2 4 3 2),tP 1 (m4 0 2 1 4 2 5 3 2),tN 0 (m3 0 2 1 4 2 5),tN 0 (m4 0 2 1 4 2 4 3 1),tN 0 (m4 0 2 1 4 2 3 3 4),tN 2 (m4 0 2 1 3 2 6 3 2),tP 1 (m3 0 2 1 3 2 6),tP 1 (m4 0 2 1 3 2 5 3 1),tP 1 (m4 0 2 1 3 2 4 3 4),tN 0 (m4 0 2 1 3 2 4 3 2),tN 0 (m4 0 2 1 2 2 7 3 2),tP 1 (m3 0 2 1 2 2 7),tP 1 (m4 0 2 1 2 2 6 3 1),tP 1 (m4 0 2 1 2 2 5 3 4),tP 1 (m4 0 2 1 2 2 5 3 2),tP 2 (m4 0 2 1 1 2 8 3 2),tN 0 (m3 0 2 1 1 2 8),tN 0 (m4 0 2 1 1 2 7 3 1),tN 0 (m4 0 2 1 1 2 6 3 4),tP 1 (m4 0 2 1 1 2 6 3 2),tN 0 (m2 0 2 1 1),tN 0 (m3 0 2 2 7 3 2),tP 1 (m3 1 3 2 3 3 1),tN 0 (m3 1 2 2 4 3 1),tN 0 (m3 1 1 2 5 3 1),tP 1 (m2 2 6 3 1)])],
  .divGuard 7644 7643 2,
  .comb 7645 [(7616,[tP 1 (m1 3 1)]),(7614,[tP 2 (m2 1 3 2 1),tN 0 (m2 1 2 2 2),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 7646 [(7617,[tP 1 (m1 3 2)]),(7614,[tP 1 (m1 1 2),tP 2 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 7647 [(7627,[tP 1 (m1 1 2)]),(7614,[tP 2 (m2 1 1 3 1),tP 1 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 7648 [(7624,[tP 1 (m2 1 2 3 2)]),(7614,[tP 2 (m1 2 1),tN 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

def stepChunk20 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4

theorem step20_ok : checkStepChunk bank (deg3Guards 1) stepChunk20 = true := by
  unfold stepChunk20 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
