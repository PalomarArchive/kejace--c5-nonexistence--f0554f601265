module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step18_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step18_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step18_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step18_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step18_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step18_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step18_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step18_sub0 : List BankStep := [
  .comb 7405 [(7397,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7382,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 2)])],
  .comb 7406 [(7396,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7382,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 2)])],
  .comb 7407 [(7371,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7382,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 3 3 1)])],
  .comb 7408 [(7379,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7382,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub0 = true := by decide +kernel

def _p_Chart1_Step18_sub1 : List BankStep := [
  .comb 7409 [(7380,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7382,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 2 3)])],
  .comb 7410 [(7383,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7382,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1)])],
  .comb 7411 [(7311,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 0 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 1)])],
  .comb 7412 [(7312,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 1)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub1 = true := by decide +kernel

def _p_Chart1_Step18_sub2 : List BankStep := [
  .comb 7413 [(7402,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 3 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 2 3 1)])],
  .comb 7414 [(7313,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 2)])],
  .comb 7415 [(7314,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 1 3 3)])],
  .comb 7416 [(7315,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub2 = true := by decide +kernel

def _p_Chart1_Step18_sub3 : List BankStep := [
  .comb 7417 [(7316,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 1 3 2)])],
  .comb 7418 [(7317,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 1)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1)])],
  .comb 7419 [(7318,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7420 [(7319,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub3 = true := by decide +kernel

def _p_Chart1_Step18_sub4 : List BankStep := [
  .comb 7421 [(7320,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 2)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 3 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 2)])],
  .comb 7422 [(7321,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 2 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 1 1 3 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 5 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 2)])],
  .comb 7423 [(7323,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 2)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0])],
  .comb 7424 [(7324,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub4 = true := by decide +kernel

def _p_Chart1_Step18_sub5 : List BankStep := [
  .comb 7425 [(7325,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 1)])],
  .comb 7426 [(7326,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 4 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 2 1)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 4 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 2 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 1)])],
  .comb 7427 [(7327,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 2)])],
  .comb 7428 [(7328,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 5 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub5 = true := by decide +kernel

def _p_Chart1_Step18_sub6 : List BankStep := [
  .comb 7429 [(7329,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 3 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7430 [(7330,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 2 3 3)])],
  .comb 7431 [(7331,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 3 2)])],
  .comb 7432 [(7332,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub6 = true := by decide +kernel

def _p_Chart1_Step18_sub7 : List BankStep := [
  .comb 7433 [(7333,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 3 2)])],
  .comb 7434 [(7334,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 3 2)])],
  .comb 7435 [(7335,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 4)])],
  .comb 7436 [(7336,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub7 = true := by decide +kernel

def _p_Chart1_Step18_sub8 : List BankStep := [
  .comb 7437 [(7337,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 3 1 1 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 2 1 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7438 [(7338,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 3 1)])],
  .comb 7439 [(7339,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 1 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 4 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 1 1 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 6 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 5 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 4 2 1 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 3 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 1 3 2)])],
  .comb 7440 [(7340,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub8 = true := by decide +kernel

def _p_Chart1_Step18_sub9 : List BankStep := [
  .comb 7441 [(7341,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 2)])],
  .comb 7442 [(7342,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 4 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 4 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 6 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 5 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 5 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 1 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 3 1)])],
  .comb 7443 [(7343,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7444 [(7344,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub9 = true := by decide +kernel

def _p_Chart1_Step18_sub10 : List BankStep := [
  .comb 7445 [(7345,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 3)])],
  .comb 7446 [(7346,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 4 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 3)])],
  .comb 7447 [(7347,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 3 2)])],
  .comb 7448 [(7348,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub10 = true := by decide +kernel

def _p_Chart1_Step18_sub11 : List BankStep := [
  .comb 7449 [(7349,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 3 1 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2)])],
  .comb 7450 [(7350,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 3 1 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1)])],
  .comb 7451 [(7351,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 2)])],
  .comb 7452 [(7352,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub11 = true := by decide +kernel

def _p_Chart1_Step18_sub12 : List BankStep := [
  .comb 7453 [(7353,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7454 [(7356,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m1 0 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 1 1)])],
  .comb 7455 [(7358,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 2)])],
  .comb 7456 [(7357,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 3 1 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub12 = true := by decide +kernel

def _p_Chart1_Step18_sub13 : List BankStep := [
  .comb 7457 [(7359,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 4 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 2 3 2)])],
  .comb 7458 [(7365,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 1)])],
  .comb 7459 [(7360,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7460 [(7361,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 3 1 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 3 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 4 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub13 = true := by decide +kernel

def _p_Chart1_Step18_sub14 : List BankStep := [
  .comb 7461 [(7362,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1)])],
  .comb 7462 [(7363,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 2)])],
  .comb 7463 [(7364,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2)])],
  .comb 7464 [(7366,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub14 = true := by decide +kernel

def _p_Chart1_Step18_sub15 : List BankStep := [
  .comb 7465 [(7367,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 3 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 1 1 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 1)])],
  .comb 7466 [(7368,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 2)])],
  .comb 7467 [(7369,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 1)])],
  .comb 7468 [(7370,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub15 = true := by decide +kernel

def _p_Chart1_Step18_sub16 : List BankStep := [
  .comb 7469 [(7407,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 1 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 3 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 3 3 2)])],
  .comb 7470 [(7372,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 1)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 5 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 5 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 5 2 2 3 4),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 7 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 6 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 5 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1)])],
  .comb 7471 [(7373,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 5),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7472 [(7374,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub16 = true := by decide +kernel

def _p_Chart1_Step18_sub17 : List BankStep := [
  .comb 7473 [(7375,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 2)])],
  .comb 7474 [(7299,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7475 [(7376,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 4 1 3 2 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 5 3 3)])],
  .comb 7476 [(7377,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub17 = true := by decide +kernel

def _p_Chart1_Step18_sub18 : List BankStep := [
  .comb 7477 [(7378,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 4 1 1 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 4 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 3 2)])],
  .comb 7478 [(7409,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 4 1 5 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 6 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 5 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 7 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 6 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 5 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 6 2 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 5 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 4 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 1)])],
  .comb 7479 [(7408,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 6 2 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 5 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 5 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 5 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 4 3 1)])],
  .comb 7480 [(7410,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 2)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 4 1 3 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 4 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 4 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 3 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub18 = true := by decide +kernel

def _p_Chart1_Step18_sub19 : List BankStep := [
  .comb 7481 [(7384,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 2)])],
  .comb 7482 [(7385,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 1)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 4 1 3 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 4 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 5 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 6 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7483 [(7386,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7484 [(7387,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 3 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 1 1 4 3 3),_p_Chart1_Step18_tN 3 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 5 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 4 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub19 = true := by decide +kernel

def _p_Chart1_Step18_sub20 : List BankStep := [
  .comb 7485 [(7403,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 2)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 4 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 5 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 4 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7486 [(7404,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 5 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2)])],
  .comb 7487 [(7388,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 1 3 3)])],
  .comb 7488 [(7390,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 5 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub20 = true := by decide +kernel

def _p_Chart1_Step18_sub21 : List BankStep := [
  .comb 7489 [(7236,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 1 2)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7490 [(7392,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 5),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7491 [(7391,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 3 3 5),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 3)])],
  .comb 7492 [(7393,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 2),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 3 1 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub21 = true := by decide +kernel

def _p_Chart1_Step18_sub22 : List BankStep := [
  .comb 7493 [(7395,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 2)])],
  .comb 7494 [(7406,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 0 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7495 [(7405,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 2 1)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7496 [(7400,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 2 2)]),(7322,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 4 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 5 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 6 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 3 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 4 2 4 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 5 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub22 = true := by decide +kernel

def _p_Chart1_Step18_sub23 : List BankStep := [
  .comb 7497 [(7401,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 1)]),(7322,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 5 1 4 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 5 1 3 2 5 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 5 1 3 2 2 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 4 1 5 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 4 1 5 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 4 1 4 2 5 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 4 1 4 2 2 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 4 1 4 2 1 3 6),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 4 1 2 2 5 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 4 1 2 2 2 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 3 1 6 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 5 2 2 3 5),_p_Chart1_Step18_tN 2 (_p_Chart1_Step18_m4 0 3 1 5 2 1 3 6),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 3 1 4 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 5 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 3 2 4 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 3 1 3 2 3 3 4),_p_Chart1_Step18_tP 3 (_p_Chart1_Step18_m4 0 3 1 3 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 7 2 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 6 2 2 3 3),_p_Chart1_Step18_tP 3 (_p_Chart1_Step18_m4 0 2 1 6 2 1 3 6),_p_Chart1_Step18_tN 3 (_p_Chart1_Step18_m4 0 2 1 5 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 4 2 4 3 1),_p_Chart1_Step18_tP 4 (_p_Chart1_Step18_m4 0 2 1 4 2 3 3 4),_p_Chart1_Step18_tN 2 (_p_Chart1_Step18_m4 0 2 1 4 2 2 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 3 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 7 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 7 2 1 3 6),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 6 2 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 4 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 5 2 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 5 2 2 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 3)])],
  .comb 7498 [(7001,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 2)])],
  .comb 7499 [(7006,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0])],
  .comb 7500 [(7010,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub23 = true := by decide +kernel

def _p_Chart1_Step18_sub24 : List BankStep := [
  .comb 7501 [(7014,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7502 [(7412,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 4 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 4 3 1)])],
  .comb 7503 [(7413,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0])],
  .comb 7504 [(7415,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub24 = true := by decide +kernel

def _p_Chart1_Step18_sub25 : List BankStep := [
  .comb 7505 [(7416,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 3)])],
  .comb 7506 [(7417,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 2)])],
  .comb 7507 [(7418,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 2)])],
  .comb 7508 [(7419,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub25 = true := by decide +kernel

def _p_Chart1_Step18_sub26 : List BankStep := [
  .comb 7509 [(7420,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 1 3 2)])],
  .comb 7510 [(7422,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 2 3 3)])],
  .comb 7511 [(7270,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 2 2 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m2 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 1 3 2)])],
  .comb 7512 [(7424,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub26 = true := by decide +kernel

def _p_Chart1_Step18_sub27 : List BankStep := [
  .comb 7513 [(7425,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 2)])],
  .comb 7514 [(7293,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 1 2 2 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 2 2 1 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m1 2 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 2 1 3 1)])],
  .comb 7515 [(7427,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 2 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 1 2 2 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m2 1 1 2 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m2 2 3 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m1 2 3)])],
  .comb 7516 [(7428,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub27 = true := by decide +kernel

def _p_Chart1_Step18_sub28 : List BankStep := [
  .comb 7517 [(7429,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 2 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 2)])],
  .comb 7518 [(7432,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7519 [(7430,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 3)])],
  .comb 7520 [(7433,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub28 = true := by decide +kernel

def _p_Chart1_Step18_sub29 : List BankStep := [
  .comb 7521 [(7431,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1)])],
  .comb 7522 [(7435,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1)])],
  .comb 7523 [(7436,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 1 3 3)])],
  .comb 7524 [(7437,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub29 = true := by decide +kernel

def _p_Chart1_Step18_sub30 : List BankStep := [
  .comb 7525 [(7438,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1)])],
  .comb 7526 [(7439,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 5 2 2 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 3 2 2 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 2 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m2 2 3 3 1)])],
  .comb 7527 [(7441,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 2)])],
  .comb 7528 [(7442,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 5 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub30 = true := by decide +kernel

def _p_Chart1_Step18_sub31 : List BankStep := [
  .comb 7529 [(7444,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 1 3 3)])],
  .comb 7530 [(7447,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0])],
  .comb 7531 [(7445,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 1 3 2)])],
  .comb 7532 [(7450,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub31 = true := by decide +kernel

def _p_Chart1_Step18_sub32 : List BankStep := [
  .comb 7533 [(7446,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1)])],
  .comb 7534 [(7451,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 1)])],
  .comb 7535 [(7452,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 3)])],
  .comb 7536 [(7453,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub32 = true := by decide +kernel

def _p_Chart1_Step18_sub33 : List BankStep := [
  .comb 7537 [(7273,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 1 2 1 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 3)])],
  .comb 7538 [(7456,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 1 3 1)])],
  .comb 7539 [(7455,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 1 3 1)])],
  .comb 7540 [(7457,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 1 2 2 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m2 1 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub33 = true := by decide +kernel

def _p_Chart1_Step18_sub34 : List BankStep := [
  .comb 7541 [(7459,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 2)])],
  .comb 7542 [(7460,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 2 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 2)])],
  .comb 7543 [(7461,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1)])],
  .comb 7544 [(7458,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub34 = true := by decide +kernel

def _p_Chart1_Step18_sub35 : List BankStep := [
  .comb 7545 [(7463,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 0 1 3 2)])],
  .comb 7546 [(7464,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 2 1)])],
  .comb 7547 [(7465,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 2)])],
  .comb 7548 [(7467,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub35 = true := by decide +kernel

def _p_Chart1_Step18_sub36 : List BankStep := [
  .comb 7549 [(7466,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 1)])],
  .comb 7550 [(7292,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)]),(7414,[_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 1 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 2 3 2)])],
  .comb 7551 [(7468,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 1)])],
  .comb 7552 [(7469,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 1 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub36 = true := by decide +kernel

def _p_Chart1_Step18_sub37 : List BankStep := [
  .comb 7553 [(7470,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 4 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 2 2 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 6 2 3 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 4 2 4 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 4 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 5 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 3 2 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 3 2 2)])],
  .comb 7554 [(7471,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 2 3 2)])],
  .comb 7555 [(7297,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 1)])],
  .comb 7556 [(7305,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 1 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub37 = true := by decide +kernel

def _p_Chart1_Step18_sub38 : List BankStep := [
  .comb 7557 [(7295,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 2 3 1)])],
  .comb 7558 [(7472,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 2 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 1 3 4)])],
  .comb 7559 [(7473,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 2 3 2)])],
  .comb 7560 [(7474,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 5 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 4 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 6 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 5 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub38 = true := by decide +kernel

def _p_Chart1_Step18_sub39 : List BankStep := [
  .comb 7561 [(7475,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 1 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 2 3)])],
  .comb 7562 [(7476,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 2 3 1)])],
  .comb 7563 [(7477,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 2)])],
  .comb 7564 [(7479,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 2 1 1 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub39 = true := by decide +kernel

def _p_Chart1_Step18_sub40 : List BankStep := [
  .comb 7565 [(7478,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 6 2 3 3 2)])],
  .comb 7566 [(7481,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 2 2 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 2)])],
  .comb 7567 [(7482,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 5 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 2)])],
  .comb 7568 [(7484,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 1 1 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 4 2 1 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 1 3 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub40 = true := by decide +kernel

def _p_Chart1_Step18_sub41 : List BankStep := [
  .comb 7569 [(7487,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 2 3 2)])],
  .comb 7570 [(7488,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 4 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 2 3 1)])],
  .comb 7571 [(7490,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 1 4 2 3 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 4 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 3 2 2 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 1 3 4)])],
  .comb 7572 [(7491,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 3 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 2 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub41 = true := by decide +kernel

def _p_Chart1_Step18_sub42 : List BankStep := [
  .comb 7573 [(7492,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 1 3 3)])],
  .comb 7574 [(7440,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 1 2 2 1 3 3)])],
  .comb 7575 [(7494,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 1)])],
  .comb 7576 [(7495,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 3 2 2),_p_Chart1_Step18_tP 3 (_p_Chart1_Step18_m3 0 1 1 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub42 = true := by decide +kernel

def _p_Chart1_Step18_sub43 : List BankStep := [
  .comb 7577 [(7496,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 2 1 2 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 5 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 3 2 3)])],
  .comb 7578 [(7497,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7414,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 3 1 5 2 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 3 1 4 2 2 3 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 6 2 4 3 2),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 2 1 5 2 2 3 5),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 4 2 4 3 2),_p_Chart1_Step18_tP 4 (_p_Chart1_Step18_m4 0 2 1 4 2 3 3 3),_p_Chart1_Step18_tN 3 (_p_Chart1_Step18_m4 0 2 1 3 2 4 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 6 2 2 3 5),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 5 2 4 3 2),_p_Chart1_Step18_tN 3 (_p_Chart1_Step18_m4 0 1 1 5 2 3 3 3),_p_Chart1_Step18_tP 4 (_p_Chart1_Step18_m4 0 1 1 4 2 4 3 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 1 1 3 2 3 3 3),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 2 2 3 3 2)])],
  .comb 7579 [(7502,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 3)])],
  .comb 7580 [(7514,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub43 = true := by decide +kernel

def _p_Chart1_Step18_sub44 : List BankStep := [
  .comb 7581 [(7554,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 2)])],
  .comb 7582 [(7225,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 1 4 2 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m2 1 2 2 2)]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 1 3 1),_p_Chart1_Step18_tP 1 _p_Chart1_Step18_m0])],
  .comb 7583 [(7550,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m3 0 1 1 1 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 1 2 1 3 4),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 5)])],
  .comb 7584 [(7553,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub44 = true := by decide +kernel

def _p_Chart1_Step18_sub45 : List BankStep := [
  .comb 7585 [(7557,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 1 1 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 3 3)])],
  .comb 7586 [(7556,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 2 1)]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 3 2)])],
  .comb 7587 [(7555,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 0 1 1 1)]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step18_tN 2 (_p_Chart1_Step18_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 2 2 3),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m3 0 2 1 2 3 1),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 1 2 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 2 3 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 2 3 1)])],
  .comb 7588 [(7558,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 1)]),(7489,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub45 = true := by decide +kernel

def _p_Chart1_Step18_sub46 : List BankStep := [
  .comb 7589 [(7559,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 1 2 1)]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 3 1)])],
  .comb 7590 [(7560,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m1 1 1)]),(7489,[_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 3 2 1 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 2 1 6 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 5 2 2 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step18_tP 2 (_p_Chart1_Step18_m4 0 1 1 7 2 1 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 6 2 2 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 1 3 1)])],
  .comb 7591 [(7564,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 1 1 2 2 2 3 1)])],
  .comb 7592 [(7483,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step18_tN 2 (_p_Chart1_Step18_m4 0 2 1 2 2 4 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 2 2 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 2 2 2 3 4),_p_Chart1_Step18_tN 1 (_p_Chart1_Step18_m4 0 2 1 1 2 5 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 1 1 2 5),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 3 3 4),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step18_tP 1 (_p_Chart1_Step18_m3 0 2 2 4 3 2),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 1 1 2 2 3 1),_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub46 = true := by decide +kernel

def _p_Chart1_Step18_sub47 : List BankStep := [
  .comb 7593 [(7570,[_p_Chart1_Step18_tN 0 _p_Chart1_Step18_m0]),(7489,[_p_Chart1_Step18_tN 0 (_p_Chart1_Step18_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step18_sub47 = true := by decide +kernel

def stepChunk18 : List BankStep := _p_Chart1_Step18_sub0 ++ _p_Chart1_Step18_sub1 ++ _p_Chart1_Step18_sub2 ++ _p_Chart1_Step18_sub3 ++ _p_Chart1_Step18_sub4 ++ _p_Chart1_Step18_sub5 ++ _p_Chart1_Step18_sub6 ++ _p_Chart1_Step18_sub7 ++ _p_Chart1_Step18_sub8 ++ _p_Chart1_Step18_sub9 ++ _p_Chart1_Step18_sub10 ++ _p_Chart1_Step18_sub11 ++ _p_Chart1_Step18_sub12 ++ _p_Chart1_Step18_sub13 ++ _p_Chart1_Step18_sub14 ++ _p_Chart1_Step18_sub15 ++ _p_Chart1_Step18_sub16 ++ _p_Chart1_Step18_sub17 ++ _p_Chart1_Step18_sub18 ++ _p_Chart1_Step18_sub19 ++ _p_Chart1_Step18_sub20 ++ _p_Chart1_Step18_sub21 ++ _p_Chart1_Step18_sub22 ++ _p_Chart1_Step18_sub23 ++ _p_Chart1_Step18_sub24 ++ _p_Chart1_Step18_sub25 ++ _p_Chart1_Step18_sub26 ++ _p_Chart1_Step18_sub27 ++ _p_Chart1_Step18_sub28 ++ _p_Chart1_Step18_sub29 ++ _p_Chart1_Step18_sub30 ++ _p_Chart1_Step18_sub31 ++ _p_Chart1_Step18_sub32 ++ _p_Chart1_Step18_sub33 ++ _p_Chart1_Step18_sub34 ++ _p_Chart1_Step18_sub35 ++ _p_Chart1_Step18_sub36 ++ _p_Chart1_Step18_sub37 ++ _p_Chart1_Step18_sub38 ++ _p_Chart1_Step18_sub39 ++ _p_Chart1_Step18_sub40 ++ _p_Chart1_Step18_sub41 ++ _p_Chart1_Step18_sub42 ++ _p_Chart1_Step18_sub43 ++ _p_Chart1_Step18_sub44 ++ _p_Chart1_Step18_sub45 ++ _p_Chart1_Step18_sub46 ++ _p_Chart1_Step18_sub47

theorem step18_ok : checkStepChunk bank (deg3Guards 1) stepChunk18 = true := by
  unfold stepChunk18 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
