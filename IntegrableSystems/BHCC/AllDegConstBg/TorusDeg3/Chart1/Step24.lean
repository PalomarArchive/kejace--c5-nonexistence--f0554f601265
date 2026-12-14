module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step24_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step24_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step24_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step24_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step24_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step24_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step24_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step24_sub0 : List BankStep := [
  .comb 7687 [(7677,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7686,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 0 1 3 2)])],
  .comb 7688 [(7683,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7686,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m1 1 1)])],
  .comb 7689 [(7684,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7686,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 1 1 3 1)])],
  .comb 7690 [(7653,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7650,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub0 = true := by decide +kernel

def _p_Chart1_Step24_sub1 : List BankStep := [
  .comb 7691 [(7664,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7650,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m1 0 1)])],
  .comb 7692 [(7687,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m1 2 2)]),(7690,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m2 1 4 3 2),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 1 1 3 3)])],
  .comb 7693 [(7678,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 0 1 2 2)]),(7690,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m2 1 3 3 1),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m3 1 2 2 1 3 1)])],
  .comb 7694 [(7673,[_p_Chart1_Step24_tN 0 _p_Chart1_Step24_m0]),(7690,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub1 = true := by decide +kernel

def _p_Chart1_Step24_sub2 : List BankStep := [
  .comb 7695 [(7689,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 0 1 2 2)]),(7690,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 1 3 3 1)])],
  .comb 7696 [(7661,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7651,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m1 2 1)])],
  .divGuard 7697 7696 0,
  .divGuard 7698 7697 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub2 = true := by decide +kernel

def _p_Chart1_Step24_sub3 : List BankStep := [
  .comb 7699 [(7099,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m3 0 2 1 5 3 2),_p_Chart1_Step24_tP 2 (_p_Chart1_Step24_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step24_tP 5 (_p_Chart1_Step24_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m3 0 2 1 3 3 2),_p_Chart1_Step24_tP 4 (_p_Chart1_Step24_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step24_tP 2 (_p_Chart1_Step24_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m3 0 2 2 3 3 2)]),(7101,[_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 2 1 2 2 2 3 2)]),(7102,[_p_Chart1_Step24_tP 2 (_p_Chart1_Step24_m3 0 2 1 4 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m3 0 2 2 4 3 2)]),(7103,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m3 0 2 1 4 3 2),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 2 1 2 2 2 3 2)])],
  .divInt 7700 7699 (2),
  .divGuard 7701 7700 0,
  .divGuard 7702 7701 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub3 = true := by decide +kernel

def _p_Chart1_Step24_sub4 : List BankStep := [
  .divGuard 7703 7702 1,
  .divGuard 7704 7703 1,
  .divGuard 7705 7704 2,
  .divGuard 7706 7705 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub4 = true := by decide +kernel

def _p_Chart1_Step24_sub5 : List BankStep := [
  .divGuard 7707 7706 3,
  .divGuard 7708 7707 3,
  .divGuard 7709 7708 4,
  .divGuard 7710 7709 4
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub5 = true := by decide +kernel

def _p_Chart1_Step24_sub6 : List BankStep := [
  .divGuard 7711 7710 5,
  .divGuard 7712 7711 5,
  .comb 7713 [(7411,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7712,[_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m3 0 2 1 1 2 1),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m2 0 2 2 2),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m3 0 1 1 2 2 1),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m3 0 1 1 1 2 2)])],
  .comb 7714 [(7498,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7712,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step24_tP 2 (_p_Chart1_Step24_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 2 2 3 3 4),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 1 2 6 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 3 1 1 2 5 3 3),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 1 2 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub6 = true := by decide +kernel

def _p_Chart1_Step24_sub7 : List BankStep := [
  .comb 7715 [(7499,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7712,[_p_Chart1_Step24_tP 2 (_p_Chart1_Step24_m4 0 3 1 2 2 5 3 2),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step24_tN 1 (_p_Chart1_Step24_m4 0 3 1 1 2 6 3 2),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 1 2 5 3 3),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 1 2 4 3 2)])],
  .comb 7716 [(7500,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7712,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 2 2 4 3 3),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 1 2 5 3 3),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 1 2 4 3 2)])],
  .comb 7717 [(7501,[_p_Chart1_Step24_tP 1 _p_Chart1_Step24_m0]),(7712,[_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 2 2 4 3 2),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 2 2 3 3 3),_p_Chart1_Step24_tP 1 (_p_Chart1_Step24_m4 0 3 1 1 2 5 3 2),_p_Chart1_Step24_tN 0 (_p_Chart1_Step24_m4 0 3 1 1 2 4 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step24_sub7 = true := by decide +kernel

def stepChunk24 : List BankStep := _p_Chart1_Step24_sub0 ++ _p_Chart1_Step24_sub1 ++ _p_Chart1_Step24_sub2 ++ _p_Chart1_Step24_sub3 ++ _p_Chart1_Step24_sub4 ++ _p_Chart1_Step24_sub5 ++ _p_Chart1_Step24_sub6 ++ _p_Chart1_Step24_sub7

theorem step24_ok : checkStepChunk bank (deg3Guards 1) stepChunk24 = true := by
  unfold stepChunk24 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
