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
  .comb 7649 [(7625,[tP 1 m0]),(7614,[tP 1 (m3 0 3 1 3 2 2),tN 3 (m4 0 3 1 3 2 1 3 1),tP 2 (m4 0 3 1 2 2 2 3 1),tN 0 (m3 0 3 1 1 2 4),tN 1 (m2 0 3 2 3),tN 0 (m3 0 2 1 4 2 2),tP 4 (m4 0 2 1 4 2 1 3 1),tN 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m3 0 2 1 2 2 4),tP 2 (m3 0 2 1 1 2 3)])],
  .comb 7650 [(7632,[tP 1 (m1 3 1)]),(7614,[tN 0 (m2 0 1 2 1)])],
  .comb 7651 [(7634,[tP 1 (m1 3 3)]),(7614,[tN 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m3 0 2 1 1 2 3),tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 4),tN 1 (m3 0 2 1 1 3 1),tN 1 (m3 0 2 2 4 3 2),tP 1 (m2 0 2 2 4),tP 1 (m3 0 2 2 3 3 1),tP 1 (m3 0 2 2 2 3 4),tN 0 (m3 0 2 2 1 3 1)])],
  .comb 7652 [(7633,[tP 1 (m1 3 1)]),(7614,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7653 [(7635,[tP 1 (m1 3 1)]),(7614,[tN 0 (m2 0 2 2 1)])],
  .comb 7654 [(7629,[tP 1 m0]),(7614,[tP 1 (m3 0 1 1 2 2 2),tP 2 (m3 0 1 1 1 2 3),tP 1 (m2 0 1 2 4)])],
  .comb 7655 [(7630,[tP 1 (m1 3 1)]),(7614,[tP 2 (m2 1 3 2 2),tN 0 (m2 1 2 2 3)])],
  .comb 7656 [(7631,[tP 1 (m2 1 2 3 2)]),(7614,[tN 0 (m1 2 1),tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7657 [(7636,[tP 1 (m2 1 1 3 1)]),(7614,[tN 0 (m3 0 2 2 2 3 1),tP 1 (m3 0 1 1 2 2 2),tP 1 (m3 0 1 1 1 2 3)])],
  .comb 7658 [(7637,[tP 1 (m1 3 2)]),(7614,[tP 2 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1),tP 2 (m3 1 5 2 1 3 1),tN 0 (m3 1 4 2 2 3 1),tN 0 (m1 2 1)])],
  .comb 7659 [(7642,[tP 1 (m1 3 1)]),(7614,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m2 0 3 2 2),tN 0 (m3 0 2 1 2 2 1),tN 1 (m3 0 2 1 1 2 2),tN 0 (m2 0 2 2 3)])],
  .comb 7660 [(7639,[tP 1 (m2 1 1 3 1)]),(7614,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m2 0 2 2 2),tP 1 (m3 0 1 1 3 2 2),tP 2 (m3 0 1 1 2 2 3),tN 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 4),tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 7661 [(7644,[tP 1 (m2 1 1 3 3)]),(7614,[tN 1 (m4 0 2 1 1 2 4 3 2),tP 1 (m3 0 2 1 1 2 4),tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 4),tN 1 (m3 0 2 2 5 3 2),tP 1 (m2 0 2 2 5),tP 1 (m3 0 2 2 4 3 1),tP 1 (m3 0 2 2 3 3 4)])],
  .comb 7662 [(7485,[tP 1 (m2 1 2 3 2)]),(7614,[tP 1 (m2 1 1 2 3),tP 1 (m1 2 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

def stepChunk21 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3

theorem step21_ok : checkStepChunk bank (deg3Guards 1) stepChunk21 = true := by
  unfold stepChunk21 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
