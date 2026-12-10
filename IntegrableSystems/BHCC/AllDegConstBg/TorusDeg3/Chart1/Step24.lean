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
  .comb 7687 [(7677,[tP 1 m0]),(7686,[tN 0 (m2 0 1 3 2)])],
  .comb 7688 [(7683,[tP 1 m0]),(7686,[tP 1 (m1 1 1)])],
  .comb 7689 [(7684,[tP 1 m0]),(7686,[tN 0 (m2 1 1 3 1)])],
  .comb 7690 [(7653,[tP 1 m0]),(7650,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 7691 [(7664,[tP 1 m0]),(7650,[tN 0 (m1 0 1)])],
  .comb 7692 [(7687,[tN 0 (m1 2 2)]),(7690,[tP 1 (m2 1 4 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 7693 [(7678,[tN 0 (m2 0 1 2 2)]),(7690,[tP 1 (m2 1 3 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 7694 [(7673,[tN 0 m0]),(7690,[tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7695 [(7689,[tN 0 (m2 0 1 2 2)]),(7690,[tN 0 (m2 1 3 3 1)])],
  .comb 7696 [(7661,[tP 1 m0]),(7651,[tN 0 (m1 2 1)])],
  .divGuard 7697 7696 0,
  .divGuard 7698 7697 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 7699 [(7099,[tP 1 (m3 0 2 1 5 3 2),tP 2 (m4 0 2 1 4 2 1 3 2),tP 5 (m4 0 2 1 3 2 2 3 2),tN 1 (m3 0 2 1 3 3 2),tP 4 (m4 0 2 1 2 2 3 3 2),tN 1 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 4 3 2),tN 1 (m4 0 2 1 1 2 2 3 2),tN 1 (m3 0 2 2 3 3 2)]),(7101,[tN 1 (m4 0 2 1 3 2 1 3 2),tN 1 (m4 0 2 1 2 2 2 3 2)]),(7102,[tP 2 (m3 0 2 1 4 3 2),tN 1 (m4 0 2 1 2 2 2 3 2),tN 1 (m3 0 2 2 4 3 2)]),(7103,[tP 1 (m3 0 2 1 4 3 2),tN 0 (m4 0 2 1 3 2 1 3 2),tN 1 (m4 0 2 1 2 2 2 3 2)])],
  .divInt 7700 7699 (2),
  .divGuard 7701 7700 0,
  .divGuard 7702 7701 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 7703 7702 1,
  .divGuard 7704 7703 1,
  .divGuard 7705 7704 2,
  .divGuard 7706 7705 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .divGuard 7707 7706 3,
  .divGuard 7708 7707 3,
  .divGuard 7709 7708 4,
  .divGuard 7710 7709 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .divGuard 7711 7710 5,
  .divGuard 7712 7711 5,
  .comb 7713 [(7411,[tP 1 m0]),(7712,[tP 1 (m3 0 2 1 1 2 1),tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 7714 [(7498,[tP 1 m0]),(7712,[tN 0 (m4 0 3 1 2 2 5 3 2),tP 2 (m4 0 3 1 2 2 4 3 3),tN 0 (m4 0 3 1 2 2 3 3 4),tP 1 (m4 0 3 1 1 2 6 3 2),tN 1 (m4 0 3 1 1 2 5 3 3),tP 1 (m4 0 3 1 1 2 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 7715 [(7499,[tP 1 m0]),(7712,[tP 2 (m4 0 3 1 2 2 5 3 2),tN 0 (m4 0 3 1 2 2 4 3 3),tN 0 (m4 0 3 1 2 2 3 3 2),tN 1 (m4 0 3 1 1 2 6 3 2),tP 1 (m4 0 3 1 1 2 5 3 3),tP 1 (m4 0 3 1 1 2 4 3 2)])],
  .comb 7716 [(7500,[tP 1 m0]),(7712,[tN 0 (m4 0 3 1 2 2 4 3 3),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 1 2 5 3 3),tN 0 (m4 0 3 1 1 2 4 3 2)])],
  .comb 7717 [(7501,[tP 1 m0]),(7712,[tN 0 (m4 0 3 1 2 2 4 3 2),tP 1 (m4 0 3 1 2 2 3 3 3),tP 1 (m4 0 3 1 1 2 5 3 2),tN 0 (m4 0 3 1 1 2 4 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

def stepChunk24 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7

theorem step24_ok : checkStepChunk bank (deg3Guards 1) stepChunk24 = true := by
  unfold stepChunk24 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
