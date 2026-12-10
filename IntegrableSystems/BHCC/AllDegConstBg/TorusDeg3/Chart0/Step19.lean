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
  .comb 6879 [(6833,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 3 2 1 3 1),tN 0 (m4 0 4 1 1 2 3 3 1),tN 0 (m4 0 4 1 1 2 2 3 2),tN 0 (m2 0 4 2 1),tP 2 (m3 0 2 1 4 3 1),tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m3 0 2 1 3 3 2),tN 1 (m4 0 2 1 2 2 2 3 1),tN 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 3 3 1),tP 2 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 6880 [(6863,[tN 0 (m1 0 1)]),(6800,[tP 1 (m2 0 2 2 1),tN 0 (m2 2 1 3 2)])],
  .comb 6881 [(6835,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 1 2 1 3 1),tP 1 (m2 0 4 2 1),tP 2 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 1 1 3 2)])],
  .comb 6882 [(6836,[tN 0 m0]),(6800,[tP 1 (m4 0 4 1 3 2 2 3 3),tP 1 (m4 0 4 1 2 2 3 3 3),tP 2 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 3 2 1 3 4),tN 0 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 2 1 2 2 2 3 4),tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 6883 [(6865,[tN 0 (m1 0 1)]),(6800,[tP 1 (m2 1 2 2 1),tN 0 (m1 2 3)])],
  .comb 6884 [(6857,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 1 2 3 3 2),tN 0 (m3 0 4 2 3 3 1),tN 0 (m3 0 4 2 1 3 1),tP 2 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 2 3 3),tP 2 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 2 2 2 3 2),tN 0 (m3 0 2 2 1 3 3)])],
  .comb 6885 [(6866,[tN 0 (m1 1 1)]),(6800,[tN 0 (m4 0 4 1 3 2 3 3 3),tN 0 (m4 0 4 1 2 2 4 3 3),tP 1 (m4 0 4 1 2 2 3 3 2),tN 0 (m4 0 4 1 1 2 1 3 1),tN 0 (m3 0 3 1 1 2 1),tN 1 (m4 0 2 1 4 2 2 3 3),tN 0 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 2 1 3 2 2 3 4),tP 2 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 2 1 2 2 3 3 4),tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m2 0 2 2 3),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6886 [(6859,[tN 0 m0]),(6800,[tP 1 (m4 0 4 1 4 2 4 3 3),tN 0 (m4 0 4 1 4 2 3 3 4),tN 0 (m4 0 4 1 2 2 6 3 3),tP 1 (m4 0 4 1 2 2 5 3 4),tP 2 (m4 0 3 1 2 2 1 3 1),tN 1 (m3 0 3 1 2 3 2),tN 0 (m4 0 3 1 1 2 2 3 1),tP 1 (m3 0 3 1 1 3 3),tP 2 (m4 0 2 1 5 2 3 3 3),tN 1 (m4 0 2 1 5 2 2 3 4),tN 0 (m4 0 2 1 4 2 4 3 3),tP 1 (m4 0 2 1 4 2 2 3 5),tN 1 (m4 0 2 1 3 2 5 3 3),tP 2 (m4 0 2 1 3 2 4 3 4),tP 2 (m4 0 2 1 3 2 1 3 1),tN 1 (m3 0 2 1 3 3 2),tP 1 (m4 0 2 1 2 2 6 3 3),tN 0 (m4 0 2 1 2 2 4 3 5),tN 0 (m4 0 2 1 2 2 2 3 1),tP 1 (m3 0 2 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 6887 [(6860,[tN 0 m0]),(6800,[tP 2 (m4 0 3 1 2 2 2 3 1),tN 1 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 1 3 3),tP 2 (m4 0 2 1 2 2 2 3 2),tN 1 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 2 1 1 2 1 3 4)])],
  .comb 6888 [(6858,[tN 0 m0]),(6800,[tN 0 (m4 0 4 1 3 2 3 3 3),tN 1 (m4 0 4 1 2 2 4 3 3),tN 0 (m4 0 4 1 2 2 3 3 4),tN 0 (m4 0 4 1 1 2 5 3 3),tN 0 (m4 0 4 1 1 2 4 3 4),tN 1 (m4 0 2 1 4 2 2 3 3),tN 2 (m4 0 2 1 3 2 3 3 3),tN 0 (m4 0 2 1 3 2 2 3 4),tP 1 (m4 0 2 1 2 2 3 3 4),tP 1 (m4 0 2 1 2 2 2 3 5),tP 1 (m4 0 2 1 1 2 5 3 3),tP 2 (m4 0 2 1 1 2 4 3 4),tP 1 (m4 0 2 1 1 2 3 3 5)])],
  .comb 6889 [(6837,[tN 0 (m1 1 1)]),(6800,[tP 1 (m2 0 2 1 1),tN 0 (m2 0 2 3 1)])],
  .comb 6890 [(6838,[tN 0 (m1 1 1)]),(6800,[tN 1 (m3 0 2 1 1 3 1),tP 1 (m2 0 2 2 2),tP 1 (m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 6891 [(6862,[tN 0 (m1 2 1)]),(6800,[tP 1 (m4 0 5 1 2 2 2 3 3),tP 2 (m4 0 5 1 1 2 3 3 3),tN 0 (m4 0 4 1 3 2 4 3 3),tN 1 (m4 0 4 1 2 2 5 3 3),tN 0 (m4 0 4 1 2 2 4 3 4),tN 0 (m4 0 4 1 1 2 6 3 3),tN 0 (m4 0 4 1 1 2 5 3 4),tP 2 (m4 0 3 1 3 2 1 3 3),tP 3 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 3 1 2 2 1 3 4),tN 1 (m4 0 3 1 1 2 3 3 3),tN 1 (m4 0 3 1 1 2 2 3 4),tP 1 (m2 0 3 2 1),tN 1 (m4 0 2 1 4 2 3 3 3),tN 2 (m4 0 2 1 3 2 4 3 3),tN 0 (m4 0 2 1 3 2 3 3 4),tP 1 (m4 0 2 1 2 2 4 3 4),tP 1 (m4 0 2 1 2 2 3 3 5),tP 1 (m4 0 2 1 1 2 6 3 3),tP 2 (m4 0 2 1 1 2 5 3 4),tP 1 (m4 0 2 1 1 2 4 3 5),tN 0 (m3 0 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 6892 [(6842,[tN 0 (m1 1 1)]),(6800,[tN 0 (m4 0 4 1 1 2 2 3 2),tN 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3),tP 2 (m2 0 2 1 1),tN 0 (m2 0 2 3 1)])],
  .comb 6893 [(6843,[tN 0 (m1 1 1)]),(6800,[tN 0 (m4 0 4 1 1 2 2 3 3),tN 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 4),tP 2 (m3 0 2 1 1 3 1),tN 0 (m3 0 2 2 1 3 1),tN 0 (m2 0 2 3 2),tP 1 (m1 0 2)])],
  .comb 6894 [(6867,[tN 0 (m1 1 1)]),(6800,[tN 0 (m3 0 2 2 3 3 1),tP 1 (m3 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 6895 [(6868,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 2 2 3 3 3),tP 1 (m4 0 4 1 1 2 4 3 3),tN 0 (m4 0 4 1 1 2 3 3 2),tP 1 (m3 0 4 1 1 3 1),tP 1 (m3 0 4 2 1 3 1),tP 1 (m2 0 3 2 1),tP 2 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 2 1 2 2 2 3 4),tN 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 4 3 3),tN 0 (m4 0 2 1 1 2 3 3 4),tP 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 2 1 1 2 2 3 3),tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 2 2 1 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 6896 [(6840,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 2 2 2 3 3),tP 1 (m4 0 4 1 1 2 2 3 4),tP 2 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 4),tN 0 (m4 0 2 1 1 2 2 3 4),tN 0 (m4 0 2 1 1 2 1 3 5),tP 1 (m2 0 2 2 1)])],
  .comb 6897 [(6841,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 2 2 3 3 1),tP 1 (m4 0 4 1 1 2 4 3 1),tP 2 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m1 0 2)])],
  .comb 6898 [(6832,[tN 0 (m1 1 1)]),(6800,[tN 0 (m4 0 4 1 1 2 3 3 2),tN 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 2 1 1 2 2 3 3),tN 0 (m3 0 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 6899 [(6869,[tN 0 (m1 1 1)]),(6800,[tP 1 (m4 0 4 1 1 2 3 3 2),tN 0 (m3 0 4 2 1 3 1),tP 2 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 2 3 3),tP 1 (m2 0 2 2 2),tP 1 (m3 0 2 2 1 3 1),tP 1 (m2 2 3 3 1),tP 1 (m2 2 2 3 2)])],
  .comb 6900 [(6834,[tN 0 (m1 1 1)]),(6800,[tN 0 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 4 1 1 2 1 3 2),tN 1 (m4 0 2 1 2 2 1 3 1),tP 2 (m3 0 2 1 2 3 2),tP 1 (m2 0 2 1 2),tP 1 (m4 0 2 1 1 2 2 3 1),tN 0 (m3 0 2 1 1 3 3),tN 0 (m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

def stepChunk19 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5

theorem step19_ok : checkStepChunk bank (deg3Guards 0) stepChunk19 = true := by
  unfold stepChunk19 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
