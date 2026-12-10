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
  .comb 7663 [(7486,[tP 1 (m2 1 2 3 2)]),(7614,[tP 1 (m2 0 1 1 1),tP 1 (m2 0 1 2 1)])],
  .comb 7664 [(7615,[tP 1 (m1 3 1)]),(7614,[tN 1 (m3 0 2 1 3 2 2),tP 1 (m3 0 2 1 2 2 3),tP 1 (m2 0 2 2 1)])],
  .comb 7665 [(7621,[tP 1 (m1 3 2)]),(7614,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 2 (m3 0 2 1 1 3 2),tN 1 (m3 0 2 2 3 3 2),tP 1 (m2 0 2 2 3),tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 4)])],
  .comb 7666 [(7622,[tP 1 (m2 1 3 3 2)]),(7614,[tN 2 (m3 0 1 1 2 2 1),tP 1 (m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7667 [(7623,[tP 1 (m2 1 2 3 2)]),(7614,[tP 1 (m3 0 1 1 2 2 3),tP 2 (m3 0 1 1 1 2 4),tN 1 (m3 0 1 1 1 2 2),tP 1 (m2 0 1 2 5),tN 0 (m2 0 1 2 3)])],
  .comb 7668 [(7667,[tP 1 m0]),(7652,[tN 0 (m3 0 1 1 1 2 3),tN 0 (m2 0 1 2 4)])],
  .comb 7669 [(7662,[tP 1 m0]),(7652,[tN 0 (m1 2 3)])],
  .comb 7670 [(7663,[tP 1 m0]),(7652,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7671 [(7649,[tP 1 m0]),(7652,[tN 0 (m3 0 3 1 2 2 2),tP 1 (m3 0 3 1 1 2 3),tP 1 (m3 0 2 1 3 2 2),tN 0 (m3 0 2 1 2 2 3)])],
  .comb 7672 [(7654,[tP 1 m0]),(7652,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 7673 [(7657,[tP 1 m0]),(7652,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 7674 [(7646,[tP 1 m0]),(7652,[tN 0 (m1 1 1),tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

def stepChunk22 : List BankStep := sub0 ++ sub1 ++ sub2

theorem step22_ok : checkStepChunk bank (deg3Guards 1) stepChunk22 = true := by
  unfold stepChunk22 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
