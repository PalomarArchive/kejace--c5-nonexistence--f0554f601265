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
  .comb 7675 [(7660,[tP 1 m0]),(7652,[tP 1 (m2 0 2 2 1),tN 0 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 7676 [(7659,[tP 1 m0]),(7652,[tP 1 (m2 0 3 2 1),tP 1 (m3 0 2 1 1 2 1),tP 1 (m2 0 2 2 2)])],
  .comb 7677 [(7665,[tP 1 m0]),(7652,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 7678 [(7666,[tP 1 m0]),(7652,[tP 1 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7679 [(7676,[tP 1 m0]),(7670,[tP 1 (m2 0 2 2 1)])],
  .comb 7680 [(7669,[tP 1 (m1 1 1)]),(7674,[tN 0 (m1 2 3)])],
  .comb 7681 [(7668,[tP 1 m0]),(7674,[tN 0 (m2 0 1 2 3)])],
  .comb 7682 [(7671,[tP 1 m0]),(7674,[tN 0 (m3 0 3 1 1 2 2),tP 1 (m2 0 3 2 3),tP 1 (m3 0 2 1 2 2 2),tN 0 (m3 0 2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7683 [(7672,[tP 1 m0]),(7674,[tN 0 (m2 0 1 2 2)])],
  .comb 7684 [(7675,[tP 1 m0]),(7674,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 7685 [(7679,[tP 1 m0]),(7674,[tP 1 (m2 0 2 2 1)])],
  .divGuard 7686 7685 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

def stepChunk23 : List BankStep := sub0 ++ sub1 ++ sub2

theorem step23_ok : checkStepChunk bank (deg3Guards 1) stepChunk23 = true := by
  unfold stepChunk23 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
