module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step12_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step12_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step12_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step12_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step12_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step12_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step12_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step12_sub0 : List BankStep := [
  .comb 5443 [(5079,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 2 2 1)])],
  .comb 5444 [(5167,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 2 2)])],
  .comb 5445 [(5168,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 3 2 1)])],
  .comb 5446 [(5169,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub0 = true := by decide +kernel

def _p_Chart1_Step12_sub1 : List BankStep := [
  .comb 5447 [(4750,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 2 2 1)])],
  .comb 5448 [(4806,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 2 1)])],
  .comb 5449 [(5172,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 2)])],
  .comb 5450 [(5174,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub1 = true := by decide +kernel

def _p_Chart1_Step12_sub2 : List BankStep := [
  .comb 5451 [(4932,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])],
  .comb 5452 [(5175,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 2 2 1)])],
  .comb 5453 [(5025,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 2 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 1 2 2)])],
  .comb 5454 [(4752,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 1 1 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub2 = true := by decide +kernel

def _p_Chart1_Step12_sub3 : List BankStep := [
  .comb 5455 [(4810,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 1 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 2 1)])],
  .comb 5456 [(3262,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 2 2 1 3 1)])],
  .comb 5457 [(5180,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5458 [(5026,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub3 = true := by decide +kernel

def _p_Chart1_Step12_sub4 : List BankStep := [
  .comb 5459 [(5181,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 1)])],
  .comb 5460 [(5027,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1)])],
  .comb 5461 [(4755,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 1)])],
  .comb 5462 [(5182,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub4 = true := by decide +kernel

def _p_Chart1_Step12_sub5 : List BankStep := [
  .comb 5463 [(5373,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 1)])],
  .comb 5464 [(5028,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 1)])],
  .comb 5465 [(5279,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5466 [(5378,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub5 = true := by decide +kernel

def _p_Chart1_Step12_sub6 : List BankStep := [
  .comb 5467 [(5186,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 2 1)])],
  .comb 5468 [(5187,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 3 2 1 3 1)])],
  .comb 5469 [(3552,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5470 [(4733,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub6 = true := by decide +kernel

def _p_Chart1_Step12_sub7 : List BankStep := [
  .comb 5471 [(5188,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 2)])],
  .comb 5472 [(5189,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 2)])],
  .comb 5473 [(5190,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 3 2 2 3 1)])],
  .comb 5474 [(5191,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub7 = true := by decide +kernel

def _p_Chart1_Step12_sub8 : List BankStep := [
  .comb 5475 [(5033,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 2)])],
  .comb 5476 [(5034,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 2)])],
  .comb 5477 [(5035,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 1)])],
  .comb 5478 [(5289,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub8 = true := by decide +kernel

def _p_Chart1_Step12_sub9 : List BankStep := [
  .comb 5479 [(5192,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 2 2 2)])],
  .comb 5480 [(5195,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 2 3 2)])],
  .comb 5481 [(5291,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 3)])],
  .comb 5482 [(5196,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub9 = true := by decide +kernel

def _p_Chart1_Step12_sub10 : List BankStep := [
  .comb 5483 [(4730,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5484 [(5039,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5485 [(5040,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5486 [(5041,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub10 = true := by decide +kernel

def _p_Chart1_Step12_sub11 : List BankStep := [
  .comb 5487 [(4765,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5488 [(4805,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5489 [(5164,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(4746,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 2 2 2 3 1)])],
  .comb 5490 [(5439,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub11 = true := by decide +kernel

def _p_Chart1_Step12_sub12 : List BankStep := [
  .comb 5491 [(3900,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 1 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 2)])],
  .comb 5492 [(3134,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 1)])],
  .comb 5493 [(5133,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5494 [(5318,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub12 = true := by decide +kernel

def _p_Chart1_Step12_sub13 : List BankStep := [
  .comb 5495 [(5002,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5496 [(5406,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 2 2 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 1 3 1)])],
  .comb 5497 [(4607,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 2 3 3)])],
  .comb 5498 [(5210,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub13 = true := by decide +kernel

def _p_Chart1_Step12_sub14 : List BankStep := [
  .comb 5499 [(5004,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 3 1)])],
  .comb 5500 [(4435,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 1 2 1)])],
  .comb 5501 [(5006,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 2 1)])],
  .comb 5502 [(4318,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub14 = true := by decide +kernel

def _p_Chart1_Step12_sub15 : List BankStep := [
  .comb 5503 [(5430,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 2 1)])],
  .comb 5504 [(5435,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 3)])],
  .comb 5505 [(5436,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5506 [(5297,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub15 = true := by decide +kernel

def _p_Chart1_Step12_sub16 : List BankStep := [
  .comb 5507 [(5484,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 4),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 2 3 1)])],
  .comb 5508 [(5485,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 2 3 1)])],
  .comb 5509 [(5486,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 2 2 1)])],
  .comb 5510 [(5487,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub16 = true := by decide +kernel

def _p_Chart1_Step12_sub17 : List BankStep := [
  .comb 5511 [(5488,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 3 1 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 1 2)])],
  .comb 5512 [(5204,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 3)])],
  .comb 5513 [(4311,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5514 [(5043,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub17 = true := by decide +kernel

def _p_Chart1_Step12_sub18 : List BankStep := [
  .comb 5515 [(3187,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5516 [(5408,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 2)])],
  .comb 5517 [(5413,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 1 3 2)])],
  .comb 5518 [(4720,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 2 3 4),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub18 = true := by decide +kernel

def _p_Chart1_Step12_sub19 : List BankStep := [
  .comb 5519 [(5414,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5520 [(4333,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 0 2)])],
  .comb 5521 [(5415,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 2)])],
  .comb 5522 [(5416,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 1 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub19 = true := by decide +kernel

def _p_Chart1_Step12_sub20 : List BankStep := [
  .comb 5523 [(5417,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5524 [(5418,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])],
  .comb 5525 [(5419,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5526 [(4722,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 3 2 3 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub20 = true := by decide +kernel

def _p_Chart1_Step12_sub21 : List BankStep := [
  .comb 5527 [(5422,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 3)])],
  .comb 5528 [(4724,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 3)])],
  .comb 5529 [(5424,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 2 4 3 4),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 2 2 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 3 3 1)])],
  .comb 5530 [(5334,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 2 1 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub21 = true := by decide +kernel

def _p_Chart1_Step12_sub22 : List BankStep := [
  .comb 5531 [(5428,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 2 1 1 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 2 1)])],
  .comb 5532 [(5427,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 3 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 2 3)])],
  .comb 5533 [(5335,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5534 [(5336,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub22 = true := by decide +kernel

def _p_Chart1_Step12_sub23 : List BankStep := [
  .comb 5535 [(5231,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 2)])],
  .comb 5536 [(5429,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 3 2 1)])],
  .comb 5537 [(4614,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 2 2)])],
  .comb 5538 [(5013,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub23 = true := by decide +kernel

def _p_Chart1_Step12_sub24 : List BankStep := [
  .comb 5539 [(5433,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5540 [(5014,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 2)])],
  .comb 5541 [(5161,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 4)])],
  .comb 5542 [(5198,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub24 = true := by decide +kernel

def _p_Chart1_Step12_sub25 : List BankStep := [
  .comb 5543 [(5434,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5544 [(5440,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 5),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 4)])],
  .comb 5545 [(5441,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 4),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 2 2 2 3 1)])],
  .comb 5546 [(5442,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 4 3 4),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub25 = true := by decide +kernel

def _p_Chart1_Step12_sub26 : List BankStep := [
  .comb 5547 [(5446,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])],
  .comb 5548 [(5447,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 3 2 1)])],
  .comb 5549 [(5170,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 2)])],
  .comb 5550 [(5448,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub26 = true := by decide +kernel

def _p_Chart1_Step12_sub27 : List BankStep := [
  .comb 5551 [(5024,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 2 2 2 3 4),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 4),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 2 1 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 3 2)])],
  .comb 5552 [(4620,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 4 2 3 3 4),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 2 2 2 3 1)])],
  .comb 5553 [(5453,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 2 1 1 2 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 2 2)])],
  .comb 5554 [(5454,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 4 3 3),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 2 1 2 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 3 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub27 = true := by decide +kernel

def _p_Chart1_Step12_sub28 : List BankStep := [
  .comb 5555 [(5086,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 3 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 3 2 1 3 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 2)])],
  .comb 5556 [(5455,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 3 1 2 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 3 2 1)])],
  .comb 5557 [(3259,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5558 [(5456,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub28 = true := by decide +kernel

def _p_Chart1_Step12_sub29 : List BankStep := [
  .comb 5559 [(5458,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 5),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 4)])],
  .comb 5560 [(5460,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 1 2 4 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 3 3 3)])],
  .comb 5561 [(5461,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 3 3 4),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 1)])],
  .comb 5562 [(5464,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 3 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 4 3 4),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub29 = true := by decide +kernel

def _p_Chart1_Step12_sub30 : List BankStep := [
  .comb 5563 [(5029,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 3)])],
  .comb 5564 [(5465,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 3)])],
  .comb 5565 [(5094,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 2)])],
  .comb 5566 [(5374,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub30 = true := by decide +kernel

def _p_Chart1_Step12_sub31 : List BankStep := [
  .comb 5567 [(5282,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 3)])],
  .comb 5568 [(5283,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 2 3 4)])],
  .comb 5569 [(5376,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 3 2 3 3 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5570 [(5467,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub31 = true := by decide +kernel

def _p_Chart1_Step12_sub32 : List BankStep := [
  .comb 5571 [(5475,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 3 3 5),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 1 2 4 3 5),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 3 2 2 3 4),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 2)])],
  .comb 5572 [(5476,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 4 1 1 2 3 3 5),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 3 3 5),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 3 1 2 2 2 3 4),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 2)])],
  .comb 5573 [(5477,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 4 1 1 2 4 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 3 1 2 2 4 3 4),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 3 1 2 2 3 3 3),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 3 2 2 3 1)])],
  .comb 5574 [(5478,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub32 = true := by decide +kernel

def _p_Chart1_Step12_sub33 : List BankStep := [
  .comb 5575 [(5383,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 2)])],
  .comb 5576 [(5479,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 3 3 2)])],
  .comb 5577 [(5480,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5470,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 4),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 2 3 3)])],
  .comb 5578 [(5107,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5142,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub33 = true := by decide +kernel

def _p_Chart1_Step12_sub34 : List BankStep := [
  .comb 5579 [(4813,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 1 1)])],
  .divGuard 5580 5579 0,
  .comb 5581 [(5364,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 1)])],
  .comb 5582 [(5365,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub34 = true := by decide +kernel

def _p_Chart1_Step12_sub35 : List BankStep := [
  .comb 5583 [(5537,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5584 [(5513,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .divGuard 5585 5584 0,
  .comb 5586 [(5340,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub35 = true := by decide +kernel

def _p_Chart1_Step12_sub36 : List BankStep := [
  .comb 5587 [(3575,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 2 1)])],
  .comb 5588 [(5377,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 1)])],
  .comb 5589 [(4561,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5590 [(5393,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub36 = true := by decide +kernel

def _p_Chart1_Step12_sub37 : List BankStep := [
  .comb 5591 [(5394,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 1 1)])],
  .divGuard 5592 5591 0,
  .comb 5593 [(4524,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5594 [(5502,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub37 = true := by decide +kernel

def _p_Chart1_Step12_sub38 : List BankStep := [
  .comb 5595 [(5345,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 1)])],
  .comb 5596 [(5379,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 1)])],
  .comb 5597 [(5351,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 2 1)])],
  .comb 5598 [(2701,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub38 = true := by decide +kernel

def _p_Chart1_Step12_sub39 : List BankStep := [
  .comb 5599 [(5321,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5600 [(5327,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 1)])],
  .comb 5601 [(5223,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 1)])],
  .comb 5602 [(5354,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub39 = true := by decide +kernel

def _p_Chart1_Step12_sub40 : List BankStep := [
  .comb 5603 [(5333,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 2 1)])],
  .comb 5604 [(4537,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 2)])],
  .comb 5605 [(2863,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(3328,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 2)])],
  .comb 5606 [(5128,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub40 = true := by decide +kernel

def _p_Chart1_Step12_sub41 : List BankStep := [
  .comb 5607 [(5310,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 0 1)])],
  .comb 5608 [(2935,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 1)])],
  .comb 5609 [(2987,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])],
  .comb 5610 [(5209,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub41 = true := by decide +kernel

def _p_Chart1_Step12_sub42 : List BankStep := [
  .comb 5611 [(5136,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 2)])],
  .comb 5612 [(5578,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 2 1)])],
  .comb 5613 [(4332,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 0 2)])],
  .comb 5614 [(4373,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub42 = true := by decide +kernel

def _p_Chart1_Step12_sub43 : List BankStep := [
  .comb 5615 [(5594,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 0 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 1 1)])],
  .comb 5616 [(5137,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5617 [(5054,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 2)])],
  .comb 5618 [(5525,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub43 = true := by decide +kernel

def _p_Chart1_Step12_sub44 : List BankStep := [
  .comb 5619 [(5141,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 2)])],
  .comb 5620 [(5143,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 1 2 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 3 3 1)])],
  .comb 5621 [(5144,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 2 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 3)])],
  .comb 5622 [(5530,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 3 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub44 = true := by decide +kernel

def _p_Chart1_Step12_sub45 : List BankStep := [
  .comb 5623 [(5531,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 3 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 1 2 1)])],
  .comb 5624 [(5147,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])],
  .comb 5625 [(5534,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5626 [(5535,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub45 = true := by decide +kernel

def _p_Chart1_Step12_sub46 : List BankStep := [
  .comb 5627 [(5536,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 3 2 1)])],
  .comb 5628 [(5362,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 2)])],
  .comb 5629 [(5432,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 2 1)])],
  .comb 5630 [(5540,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub46 = true := by decide +kernel

def _p_Chart1_Step12_sub47 : List BankStep := [
  .comb 5631 [(5157,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5632 [(5158,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 1)])],
  .comb 5633 [(5160,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 1)])],
  .comb 5634 [(5542,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub47 = true := by decide +kernel

def _p_Chart1_Step12_sub48 : List BankStep := [
  .comb 5635 [(5078,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])],
  .comb 5636 [(5162,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 1 3 2 1 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 3 3 1)])],
  .comb 5637 [(5076,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 1 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 2 3 1)])],
  .comb 5638 [(5201,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 1 3 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub48 = true := by decide +kernel

def _p_Chart1_Step12_sub49 : List BankStep := [
  .comb 5639 [(5445,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 1 2 2 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 1 1 3 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 3)])],
  .comb 5640 [(5443,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 3 1 1 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 2 2 1)])],
  .comb 5641 [(5444,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 1 2 2),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 1 1 2 2 2)])],
  .comb 5642 [(4457,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub49 = true := by decide +kernel

def _p_Chart1_Step12_sub50 : List BankStep := [
  .comb 5643 [(4521,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 3 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 1)])],
  .comb 5644 [(5549,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 1)])],
  .comb 5645 [(5550,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 3 2 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 1 1 4 2 1)])],
  .comb 5646 [(5083,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub50 = true := by decide +kernel

def _p_Chart1_Step12_sub51 : List BankStep := [
  .comb 5647 [(5452,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 2 2 1)])],
  .comb 5648 [(5555,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1)])],
  .comb 5649 [(5556,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 3 2 1)])],
  .comb 5650 [(5459,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub51 = true := by decide +kernel

def _p_Chart1_Step12_sub52 : List BankStep := [
  .comb 5651 [(5561,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 1)])],
  .comb 5652 [(5462,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 3 3 1)])],
  .comb 5653 [(5184,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 2 2 1)])],
  .comb 5654 [(5202,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub52 = true := by decide +kernel

def _p_Chart1_Step12_sub53 : List BankStep := [
  .comb 5655 [(5199,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 2 3 1)])],
  .comb 5656 [(5565,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 2 1)])],
  .comb 5657 [(5567,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 3 1)])],
  .comb 5658 [(5491,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 0 3),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub53 = true := by decide +kernel

def _p_Chart1_Step12_sub54 : List BankStep := [
  .comb 5659 [(3901,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5660 [(5375,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 2 2)])],
  .comb 5661 [(4551,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5662 [(5471,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub54 = true := by decide +kernel

def _p_Chart1_Step12_sub55 : List BankStep := [
  .comb 5663 [(5472,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 3 2 1 3 2)])],
  .comb 5664 [(5473,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m4 0 1 1 3 2 2 3 1)])],
  .comb 5665 [(5576,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 1 1 1 2 2)])],
  .comb 5666 [(5481,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 1 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m2 0 1 1 3),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 2 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub55 = true := by decide +kernel

def _p_Chart1_Step12_sub56 : List BankStep := [
  .comb 5667 [(5194,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 3 2)])],
  .comb 5668 [(5197,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 2 2 1)])],
  .comb 5669 [(5101,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 2 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 2)])],
  .comb 5670 [(5541,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub56 = true := by decide +kernel

def _p_Chart1_Step12_sub57 : List BankStep := [
  .comb 5671 [(5104,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0])],
  .divGuard 5672 5671 1,
  .divGuard 5673 5672 3,
  .comb 5674 [(5543,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub57 = true := by decide +kernel

def _p_Chart1_Step12_sub58 : List BankStep := [
  .comb 5675 [(5511,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 1 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 3)])],
  .comb 5676 [(4520,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5105,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 0 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5677 [(4517,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 2 1)])],
  .comb 5678 [(4518,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub58 = true := by decide +kernel

def _p_Chart1_Step12_sub59 : List BankStep := [
  .comb 5679 [(5342,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 0 1)])],
  .comb 5680 [(3773,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])],
  .comb 5681 [(3790,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5682 [(5241,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub59 = true := by decide +kernel

def _p_Chart1_Step12_sub60 : List BankStep := [
  .comb 5683 [(5612,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 1)])],
  .comb 5684 [(5664,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5685 [(5636,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5668,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5686 [(3714,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub60 = true := by decide +kernel

def _p_Chart1_Step12_sub61 : List BankStep := [
  .comb 5687 [(3730,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5688 [(5685,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 1)])],
  .comb 5689 [(5135,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5690 [(5257,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub61 = true := by decide +kernel

def _p_Chart1_Step12_sub62 : List BankStep := [
  .comb 5691 [(5450,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 2 1)])],
  .comb 5692 [(5258,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5693 [(5355,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 0 1)])],
  .comb 5694 [(5667,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub62 = true := by decide +kernel

def _p_Chart1_Step12_sub63 : List BankStep := [
  .comb 5695 [(5159,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 2 1)])],
  .comb 5696 [(5125,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 3 1)])],
  .comb 5697 [(5663,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5606,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5698 [(5309,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub63 = true := by decide +kernel

def _p_Chart1_Step12_sub64 : List BankStep := [
  .comb 5699 [(5514,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 1 3 1)])],
  .comb 5700 [(2726,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 2)])],
  .comb 5701 [(5593,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5702 [(5046,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub64 = true := by decide +kernel

def _p_Chart1_Step12_sub65 : List BankStep := [
  .comb 5703 [(2793,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5704 [(5497,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 2)])],
  .comb 5705 [(5248,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 3 1)])],
  .comb 5706 [(5346,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub65 = true := by decide +kernel

def _p_Chart1_Step12_sub66 : List BankStep := [
  .comb 5707 [(5521,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 3 2)])],
  .comb 5708 [(5618,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 3 3)])],
  .comb 5709 [(5217,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 2 3 1)])],
  .comb 5710 [(5599,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub66 = true := by decide +kernel

def _p_Chart1_Step12_sub67 : List BankStep := [
  .comb 5711 [(5323,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 2)])],
  .comb 5712 [(5218,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 3 3 1)])],
  .comb 5713 [(5329,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 2 3 1)])],
  .comb 5714 [(5601,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub67 = true := by decide +kernel

def _p_Chart1_Step12_sub68 : List BankStep := [
  .comb 5715 [(5326,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 1)])],
  .comb 5716 [(5600,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5717 [(5349,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 1)])],
  .comb 5718 [(5330,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub68 = true := by decide +kernel

def _p_Chart1_Step12_sub69 : List BankStep := [
  .comb 5719 [(5332,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5720 [(5226,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 1)])],
  .comb 5721 [(5622,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 1 3 2)])],
  .comb 5722 [(5426,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub69 = true := by decide +kernel

def _p_Chart1_Step12_sub70 : List BankStep := [
  .comb 5723 [(5624,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 2)])],
  .comb 5724 [(5626,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 3)])],
  .comb 5725 [(5338,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 1 1 1 3 2)])],
  .comb 5726 [(4717,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub70 = true := by decide +kernel

def _p_Chart1_Step12_sub71 : List BankStep := [
  .comb 5727 [(5236,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 1)])],
  .comb 5728 [(5586,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])],
  .comb 5729 [(5341,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5730 [(5237,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub71 = true := by decide +kernel

def _p_Chart1_Step12_sub72 : List BankStep := [
  .comb 5731 [(5240,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5732 [(5682,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 3 3 1)])],
  .comb 5733 [(5679,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 3 3 2)])],
  .comb 5734 [(5348,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub72 = true := by decide +kernel

def _p_Chart1_Step12_sub73 : List BankStep := [
  .comb 5735 [(5347,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])],
  .comb 5736 [(5597,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5737 [(5319,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 2 3 1)])],
  .comb 5738 [(3319,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub73 = true := by decide +kernel

def _p_Chart1_Step12_sub74 : List BankStep := [
  .divGuard 5739 5738 1,
  .comb 5740 [(5598,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 2 3 1)])],
  .comb 5741 [(5331,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5742 [(5255,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub74 = true := by decide +kernel

def _p_Chart1_Step12_sub75 : List BankStep := [
  .divGuard 5743 5742 1,
  .comb 5744 [(5256,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 3 2)])],
  .divGuard 5745 5744 1,
  .comb 5746 [(5690,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub75 = true := by decide +kernel

def _p_Chart1_Step12_sub76 : List BankStep := [
  .comb 5747 [(5692,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 2 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 2 2 1 3 2)])],
  .comb 5748 [(5693,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 3 3 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 1 1 2 2 3 3)])],
  .comb 5749 [(5602,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])],
  .comb 5750 [(5357,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 1 1 2 3 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub76 = true := by decide +kernel

def _p_Chart1_Step12_sub77 : List BankStep := [
  .comb 5751 [(5358,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 1 3 2)])],
  .comb 5752 [(5604,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 0 1 1 2 3 3)])],
  .comb 5753 [(5605,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 2)])],
  .comb 5754 [(5360,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub77 = true := by decide +kernel

def _p_Chart1_Step12_sub78 : List BankStep := [
  .comb 5755 [(5431,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5756 [(5628,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 3 3 1)])],
  .comb 5757 [(5580,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5758 [(5363,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub78 = true := by decide +kernel

def _p_Chart1_Step12_sub79 : List BankStep := [
  .comb 5759 [(5583,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 1)])],
  .comb 5760 [(5267,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 2)])],
  .comb 5761 [(5265,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 1 2)])],
  .comb 5762 [(5387,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub79 = true := by decide +kernel

def _p_Chart1_Step12_sub80 : List BankStep := [
  .comb 5763 [(5371,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2)])],
  .comb 5764 [(5370,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 3 3 1)])],
  .comb 5765 [(5369,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 1 3 2)])],
  .comb 5766 [(5273,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub80 = true := by decide +kernel

def _p_Chart1_Step12_sub81 : List BankStep := [
  .comb 5767 [(5581,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 1 3 1)])],
  .comb 5768 [(5582,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5769 [(5372,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 3 3 1)])],
  .comb 5770 [(5463,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub81 = true := by decide +kernel

def _p_Chart1_Step12_sub82 : List BankStep := [
  .comb 5771 [(5278,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 2 3 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m3 0 1 2 2 3 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 2 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 3 3 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m3 1 1 2 2 3 2)])],
  .comb 5772 [(5564,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 3)])],
  .comb 5773 [(5407,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5774 [(5659,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub82 = true := by decide +kernel

def _p_Chart1_Step12_sub83 : List BankStep := [
  .comb 5775 [(5568,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])],
  .comb 5776 [(5281,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5777 [(5588,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5778 [(5466,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub83 = true := by decide +kernel

def _p_Chart1_Step12_sub84 : List BankStep := [
  .comb 5779 [(5287,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0])],
  .divGuard 5780 5779 1,
  .comb 5781 [(5596,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5782 [(5380,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub84 = true := by decide +kernel

def _p_Chart1_Step12_sub85 : List BankStep := [
  .comb 5783 [(5381,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m4 0 2 1 1 2 2 3 2)])],
  .comb 5784 [(5382,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m4 0 2 1 2 2 1 3 2)])],
  .comb 5785 [(5574,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 3 3 1)])],
  .comb 5786 [(5575,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub85 = true := by decide +kernel

def _p_Chart1_Step12_sub86 : List BankStep := [
  .comb 5787 [(5666,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 2 2 1 3 1)])],
  .comb 5788 [(5384,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 3 2)])],
  .comb 5789 [(5266,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 0 2)])],
  .divGuard 5790 5789 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub86 = true := by decide +kernel

def _p_Chart1_Step12_sub87 : List BankStep := [
  .comb 5791 [(5294,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 2 3 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 1 3 2)])],
  .comb 5792 [(5296,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 1 3 1)])],
  .comb 5793 [(5389,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 2 3 2),_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 1 3 3)])],
  .comb 5794 [(5298,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub87 = true := by decide +kernel

def _p_Chart1_Step12_sub88 : List BankStep := [
  .comb 5795 [(5304,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 2 3 2)])],
  .comb 5796 [(5589,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 2 2 1 3 2),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 2 3 3)])],
  .comb 5797 [(5303,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 2 3 2)])],
  .divGuard 5798 5797 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub88 = true := by decide +kernel

def _p_Chart1_Step12_sub89 : List BankStep := [
  .comb 5799 [(5590,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 2 3 1)])],
  .comb 5800 [(5592,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5801 [(5395,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 2)])],
  .comb 5802 [(5396,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub89 = true := by decide +kernel

def _p_Chart1_Step12_sub90 : List BankStep := [
  .comb 5803 [(5397,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 2 3 1)])],
  .comb 5804 [(5305,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0])],
  .divGuard 5805 5804 1,
  .comb 5806 [(5398,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub90 = true := by decide +kernel

def _p_Chart1_Step12_sub91 : List BankStep := [
  .comb 5807 [(5402,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5286,[_p_Chart1_Step12_tN 1 (_p_Chart1_Step12_m2 1 1 2 1),_p_Chart1_Step12_tP 2 (_p_Chart1_Step12_m1 2 2)])],
  .comb 5808 [(4964,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5720,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 0 1)])],
  .divGuard 5809 5808 3,
  .comb 5810 [(5788,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5720,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub91 = true := by decide +kernel

def _p_Chart1_Step12_sub92 : List BankStep := [
  .comb 5811 [(5810,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5809,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 1 3 1)])],
  .comb 5812 [(5519,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5423,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 0 1)])],
  .comb 5813 [(5611,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5619,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0])],
  .comb 5814 [(5694,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5696,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub92 = true := by decide +kernel

def _p_Chart1_Step12_sub93 : List BankStep := [
  .comb 5815 [(5689,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5696,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 1)])],
  .divGuard 5816 5815 3,
  .comb 5817 [(5814,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5816,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 3 1)])],
  .comb 5818 [(3807,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub93 = true := by decide +kernel

def _p_Chart1_Step12_sub94 : List BankStep := [
  .comb 5819 [(3824,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5820 [(5545,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 2 1 3 1)])],
  .comb 5821 [(5546,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 3 1)])],
  .comb 5822 [(4522,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub94 = true := by decide +kernel

def _p_Chart1_Step12_sub95 : List BankStep := [
  .comb 5823 [(4523,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])],
  .comb 5824 [(5812,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 1 1),_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 1)])],
  .comb 5825 [(5701,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 1 1)])],
  .comb 5826 [(5438,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub95 = true := by decide +kernel

def _p_Chart1_Step12_sub96 : List BankStep := [
  .comb 5827 [(5573,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5509,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])],
  .comb 5828 [(3760,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 0 1 1 1 2 1)])],
  .comb 5829 [(5544,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 2 1 3 1)])],
  .comb 5830 [(5821,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub96 = true := by decide +kernel

def _p_Chart1_Step12_sub97 : List BankStep := [
  .comb 5831 [(5451,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 1 1 2 1)])],
  .comb 5832 [(5518,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m2 0 1 3 1)])],
  .comb 5833 [(5750,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 1 1 3 1)])],
  .comb 5834 [(5751,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub97 = true := by decide +kernel

def _p_Chart1_Step12_sub98 : List BankStep := [
  .comb 5835 [(5752,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 1 1)])],
  .comb 5836 [(5528,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m1 3 1)])],
  .comb 5837 [(5504,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m1 2 1)])],
  .comb 5838 [(5572,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub98 = true := by decide +kernel

def _p_Chart1_Step12_sub99 : List BankStep := [
  .comb 5839 [(3743,[_p_Chart1_Step12_tN 0 _p_Chart1_Step12_m0]),(5508,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 1 3 1)])],
  .comb 5840 [(3135,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5469,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m4 0 1 1 1 2 2 3 1)])],
  .comb 5841 [(3185,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5469,[_p_Chart1_Step12_tN 0 (_p_Chart1_Step12_m3 0 1 1 1 3 1)])],
  .comb 5842 [(5404,[_p_Chart1_Step12_tP 1 _p_Chart1_Step12_m0]),(5469,[_p_Chart1_Step12_tP 1 (_p_Chart1_Step12_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step12_sub99 = true := by decide +kernel

def stepChunk12 : List BankStep := _p_Chart1_Step12_sub0 ++ _p_Chart1_Step12_sub1 ++ _p_Chart1_Step12_sub2 ++ _p_Chart1_Step12_sub3 ++ _p_Chart1_Step12_sub4 ++ _p_Chart1_Step12_sub5 ++ _p_Chart1_Step12_sub6 ++ _p_Chart1_Step12_sub7 ++ _p_Chart1_Step12_sub8 ++ _p_Chart1_Step12_sub9 ++ _p_Chart1_Step12_sub10 ++ _p_Chart1_Step12_sub11 ++ _p_Chart1_Step12_sub12 ++ _p_Chart1_Step12_sub13 ++ _p_Chart1_Step12_sub14 ++ _p_Chart1_Step12_sub15 ++ _p_Chart1_Step12_sub16 ++ _p_Chart1_Step12_sub17 ++ _p_Chart1_Step12_sub18 ++ _p_Chart1_Step12_sub19 ++ _p_Chart1_Step12_sub20 ++ _p_Chart1_Step12_sub21 ++ _p_Chart1_Step12_sub22 ++ _p_Chart1_Step12_sub23 ++ _p_Chart1_Step12_sub24 ++ _p_Chart1_Step12_sub25 ++ _p_Chart1_Step12_sub26 ++ _p_Chart1_Step12_sub27 ++ _p_Chart1_Step12_sub28 ++ _p_Chart1_Step12_sub29 ++ _p_Chart1_Step12_sub30 ++ _p_Chart1_Step12_sub31 ++ _p_Chart1_Step12_sub32 ++ _p_Chart1_Step12_sub33 ++ _p_Chart1_Step12_sub34 ++ _p_Chart1_Step12_sub35 ++ _p_Chart1_Step12_sub36 ++ _p_Chart1_Step12_sub37 ++ _p_Chart1_Step12_sub38 ++ _p_Chart1_Step12_sub39 ++ _p_Chart1_Step12_sub40 ++ _p_Chart1_Step12_sub41 ++ _p_Chart1_Step12_sub42 ++ _p_Chart1_Step12_sub43 ++ _p_Chart1_Step12_sub44 ++ _p_Chart1_Step12_sub45 ++ _p_Chart1_Step12_sub46 ++ _p_Chart1_Step12_sub47 ++ _p_Chart1_Step12_sub48 ++ _p_Chart1_Step12_sub49 ++ _p_Chart1_Step12_sub50 ++ _p_Chart1_Step12_sub51 ++ _p_Chart1_Step12_sub52 ++ _p_Chart1_Step12_sub53 ++ _p_Chart1_Step12_sub54 ++ _p_Chart1_Step12_sub55 ++ _p_Chart1_Step12_sub56 ++ _p_Chart1_Step12_sub57 ++ _p_Chart1_Step12_sub58 ++ _p_Chart1_Step12_sub59 ++ _p_Chart1_Step12_sub60 ++ _p_Chart1_Step12_sub61 ++ _p_Chart1_Step12_sub62 ++ _p_Chart1_Step12_sub63 ++ _p_Chart1_Step12_sub64 ++ _p_Chart1_Step12_sub65 ++ _p_Chart1_Step12_sub66 ++ _p_Chart1_Step12_sub67 ++ _p_Chart1_Step12_sub68 ++ _p_Chart1_Step12_sub69 ++ _p_Chart1_Step12_sub70 ++ _p_Chart1_Step12_sub71 ++ _p_Chart1_Step12_sub72 ++ _p_Chart1_Step12_sub73 ++ _p_Chart1_Step12_sub74 ++ _p_Chart1_Step12_sub75 ++ _p_Chart1_Step12_sub76 ++ _p_Chart1_Step12_sub77 ++ _p_Chart1_Step12_sub78 ++ _p_Chart1_Step12_sub79 ++ _p_Chart1_Step12_sub80 ++ _p_Chart1_Step12_sub81 ++ _p_Chart1_Step12_sub82 ++ _p_Chart1_Step12_sub83 ++ _p_Chart1_Step12_sub84 ++ _p_Chart1_Step12_sub85 ++ _p_Chart1_Step12_sub86 ++ _p_Chart1_Step12_sub87 ++ _p_Chart1_Step12_sub88 ++ _p_Chart1_Step12_sub89 ++ _p_Chart1_Step12_sub90 ++ _p_Chart1_Step12_sub91 ++ _p_Chart1_Step12_sub92 ++ _p_Chart1_Step12_sub93 ++ _p_Chart1_Step12_sub94 ++ _p_Chart1_Step12_sub95 ++ _p_Chart1_Step12_sub96 ++ _p_Chart1_Step12_sub97 ++ _p_Chart1_Step12_sub98 ++ _p_Chart1_Step12_sub99

theorem step12_ok : checkStepChunk bank (deg3Guards 1) stepChunk12 = true := by
  unfold stepChunk12 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
