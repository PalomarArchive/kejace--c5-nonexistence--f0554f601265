module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step15_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step15_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step15_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step15_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step15_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step15_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step15_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step15_sub0 : List BankStep := [
  .comb 6604 [(5697,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 2)])],
  .comb 6605 [(5684,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 2 3 1)])],
  .comb 6606 [(6582,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 1)])],
  .comb 6607 [(6552,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub0 = true := by decide +kernel

def _p_Chart1_Step15_sub1 : List BankStep := [
  .comb 6608 [(6553,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 2)])],
  .comb 6609 [(6555,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 2)])],
  .comb 6610 [(6556,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 2)])],
  .comb 6611 [(6500,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub1 = true := by decide +kernel

def _p_Chart1_Step15_sub2 : List BankStep := [
  .comb 6612 [(6228,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5900,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 2 1)])],
  .comb 6613 [(6113,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6614 [(6472,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])],
  .comb 6615 [(6473,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub2 = true := by decide +kernel

def _p_Chart1_Step15_sub3 : List BankStep := [
  .comb 6616 [(6377,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6617 [(6119,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 1)])],
  .comb 6618 [(6326,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 0 2)])],
  .comb 6619 [(6479,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub3 = true := by decide +kernel

def _p_Chart1_Step15_sub4 : List BankStep := [
  .comb 6620 [(6481,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1)])],
  .comb 6621 [(6483,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 1)])],
  .comb 6622 [(6484,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 2 2)])],
  .comb 6623 [(6485,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub4 = true := by decide +kernel

def _p_Chart1_Step15_sub5 : List BankStep := [
  .comb 6624 [(6482,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 3 1)])],
  .comb 6625 [(6373,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 1 3 1)])],
  .comb 6626 [(6589,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 1 3 1)])],
  .comb 6627 [(6489,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub5 = true := by decide +kernel

def _p_Chart1_Step15_sub6 : List BankStep := [
  .comb 6628 [(6490,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 2 1)])],
  .comb 6629 [(6601,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])],
  .comb 6630 [(6379,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 1)])],
  .comb 6631 [(6300,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub6 = true := by decide +kernel

def _p_Chart1_Step15_sub7 : List BankStep := [
  .comb 6632 [(6493,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 1 2)])],
  .comb 6633 [(6494,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 2)])],
  .comb 6634 [(6495,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 2)])],
  .comb 6635 [(6496,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub7 = true := by decide +kernel

def _p_Chart1_Step15_sub8 : List BankStep := [
  .comb 6636 [(6498,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 3 1)])],
  .comb 6637 [(6139,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 1)])],
  .comb 6638 [(6140,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 2 3 1)])],
  .comb 6639 [(6388,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub8 = true := by decide +kernel

def _p_Chart1_Step15_sub9 : List BankStep := [
  .comb 6640 [(6574,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 0 1)])],
  .comb 6641 [(6511,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1)])],
  .comb 6642 [(6510,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 1)])],
  .comb 6643 [(6509,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub9 = true := by decide +kernel

def _p_Chart1_Step15_sub10 : List BankStep := [
  .comb 6644 [(6508,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 1 3 1)])],
  .comb 6645 [(6515,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2)])],
  .comb 6646 [(6516,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1)])],
  .comb 6647 [(6370,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub10 = true := by decide +kernel

def _p_Chart1_Step15_sub11 : List BankStep := [
  .comb 6648 [(6518,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 1)])],
  .comb 6649 [(6519,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 1 3 1)])],
  .comb 6650 [(6520,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2)])],
  .comb 6651 [(6521,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub11 = true := by decide +kernel

def _p_Chart1_Step15_sub12 : List BankStep := [
  .comb 6652 [(6522,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1)])],
  .comb 6653 [(6360,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6654 [(6564,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6655 [(6376,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub12 = true := by decide +kernel

def _p_Chart1_Step15_sub13 : List BankStep := [
  .comb 6656 [(6321,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])],
  .comb 6657 [(6292,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 2)])],
  .comb 6658 [(6577,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6659 [(6533,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub13 = true := by decide +kernel

def _p_Chart1_Step15_sub14 : List BankStep := [
  .comb 6660 [(6536,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6661 [(6535,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6662 [(6539,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 1)])],
  .comb 6663 [(6506,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub14 = true := by decide +kernel

def _p_Chart1_Step15_sub15 : List BankStep := [
  .comb 6664 [(6538,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6665 [(6544,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 2 3 1)])],
  .comb 6666 [(6547,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6667 [(6549,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub15 = true := by decide +kernel

def _p_Chart1_Step15_sub16 : List BankStep := [
  .comb 6668 [(6383,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])],
  .comb 6669 [(6330,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 2)])],
  .comb 6670 [(6386,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 2)])],
  .comb 6671 [(6559,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6187,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub16 = true := by decide +kernel

def _p_Chart1_Step15_sub17 : List BankStep := [
  .comb 6672 [(6590,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(5859,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .comb 6673 [(6655,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5857,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .comb 6674 [(6528,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5759,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .comb 6675 [(6610,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5645,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub17 = true := by decide +kernel

def _p_Chart1_Step15_sub18 : List BankStep := [
  .comb 6676 [(6669,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5649,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6677 [(6657,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5856,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .comb 6678 [(6530,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(5923,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .comb 6679 [(6675,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(5924,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub18 = true := by decide +kernel

def _p_Chart1_Step15_sub19 : List BankStep := [
  .comb 6680 [(6609,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(5942,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6681 [(6557,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5937,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6682 [(6649,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 2 1)])],
  .comb 6683 [(6532,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub19 = true := by decide +kernel

def _p_Chart1_Step15_sub20 : List BankStep := [
  .comb 6684 [(6599,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 1 1)])],
  .comb 6685 [(6512,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6686 [(6540,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])],
  .comb 6687 [(6603,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub20 = true := by decide +kernel

def _p_Chart1_Step15_sub21 : List BankStep := [
  .comb 6688 [(6541,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])],
  .comb 6689 [(6604,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6690 [(6542,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6691 [(6605,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6502,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub21 = true := by decide +kernel

def _p_Chart1_Step15_sub22 : List BankStep := [
  .comb 6692 [(6650,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6693 [(6659,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6694 [(6534,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 1 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 2 1)])],
  .comb 6695 [(6661,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 0 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub22 = true := by decide +kernel

def _p_Chart1_Step15_sub23 : List BankStep := [
  .comb 6696 [(6513,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 1)])],
  .comb 6697 [(6514,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6698 [(6665,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6699 [(6619,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub23 = true := by decide +kernel

def _p_Chart1_Step15_sub24 : List BankStep := [
  .comb 6700 [(6381,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6701 [(6667,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 1)])],
  .comb 6702 [(6567,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6703 [(6668,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6503,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub24 = true := by decide +kernel

def _p_Chart1_Step15_sub25 : List BankStep := [
  .comb 6704 [(6468,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6705 [(6471,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])],
  .comb 6706 [(6699,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6707 [(6620,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub25 = true := by decide +kernel

def _p_Chart1_Step15_sub26 : List BankStep := [
  .comb 6708 [(6621,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1)])],
  .comb 6709 [(6624,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 2 1)])],
  .comb 6710 [(6622,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 2)])],
  .comb 6711 [(6623,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub26 = true := by decide +kernel

def _p_Chart1_Step15_sub27 : List BankStep := [
  .comb 6712 [(6220,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 2 3 1)])],
  .comb 6713 [(6221,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 2)])],
  .comb 6714 [(6593,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 3 2)])],
  .comb 6715 [(6595,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub27 = true := by decide +kernel

def _p_Chart1_Step15_sub28 : List BankStep := [
  .comb 6716 [(6596,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 2)])],
  .comb 6717 [(6597,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 2)])],
  .comb 6718 [(6223,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6719 [(6634,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub28 = true := by decide +kernel

def _p_Chart1_Step15_sub29 : List BankStep := [
  .comb 6720 [(6635,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 1)])],
  .comb 6721 [(6633,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 3 1)])],
  .comb 6722 [(6612,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 2)])],
  .comb 6723 [(6229,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub29 = true := by decide +kernel

def _p_Chart1_Step15_sub30 : List BankStep := [
  .comb 6724 [(6387,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 2)])],
  .comb 6725 [(6334,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 2)])],
  .comb 6726 [(6346,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6727 [(6572,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub30 = true := by decide +kernel

def _p_Chart1_Step15_sub31 : List BankStep := [
  .comb 6728 [(6642,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 1)])],
  .comb 6729 [(6641,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1)])],
  .comb 6730 [(6643,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 1)])],
  .comb 6731 [(6644,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub31 = true := by decide +kernel

def _p_Chart1_Step15_sub32 : List BankStep := [
  .comb 6732 [(6682,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 1)])],
  .comb 6733 [(6692,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2)])],
  .comb 6734 [(6651,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 1)])],
  .comb 6735 [(6656,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub32 = true := by decide +kernel

def _p_Chart1_Step15_sub33 : List BankStep := [
  .comb 6736 [(6673,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 2)])],
  .comb 6737 [(6677,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 2 2)])],
  .comb 6738 [(6658,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 2 2 1)])],
  .comb 6739 [(6683,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub33 = true := by decide +kernel

def _p_Chart1_Step15_sub34 : List BankStep := [
  .comb 6740 [(6693,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 2)])],
  .comb 6741 [(6695,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6742 [(6663,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 2 1)])],
  .comb 6743 [(6684,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub34 = true := by decide +kernel

def _p_Chart1_Step15_sub35 : List BankStep := [
  .comb 6744 [(6698,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1)])],
  .comb 6745 [(6701,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tN 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 2)])],
  .comb 6746 [(6676,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 2 2 2)])],
  .comb 6747 [(6670,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6318,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub35 = true := by decide +kernel

def _p_Chart1_Step15_sub36 : List BankStep := [
  .comb 6748 [(6735,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5854,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0])],
  .comb 6749 [(6525,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5855,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0])],
  .comb 6750 [(6591,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(5878,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .comb 6751 [(6746,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5870,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub36 = true := by decide +kernel

def _p_Chart1_Step15_sub37 : List BankStep := [
  .comb 6752 [(6747,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(5877,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6753 [(6680,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6006,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6754 [(6563,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6504,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1)])],
  .comb 6755 [(6734,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6504,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub37 = true := by decide +kernel

def _p_Chart1_Step15_sub38 : List BankStep := [
  .comb 6756 [(6645,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6504,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6757 [(6517,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6504,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 1)])],
  .comb 6758 [(6745,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6504,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])],
  .comb 6759 [(6545,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6504,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub38 = true := by decide +kernel

def _p_Chart1_Step15_sub39 : List BankStep := [
  .comb 6760 [(6652,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6761 [(6660,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 1 1)])],
  .comb 6762 [(6666,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 2 1)])],
  .comb 6763 [(6664,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub39 = true := by decide +kernel

def _p_Chart1_Step15_sub40 : List BankStep := [
  .comb 6764 [(6548,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6765 [(6646,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6766 [(6546,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 1)])],
  .comb 6767 [(6744,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6505,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub40 = true := by decide +kernel

def _p_Chart1_Step15_sub41 : List BankStep := [
  .comb 6768 [(6602,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0]),(6592,[_p_Chart1_Step15_tP 1 _p_Chart1_Step15_m0])],
  .divGuard 6769 6768 0,
  .divGuard 6770 6769 1,
  .divGuard 6771 6770 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub41 = true := by decide +kernel

def _p_Chart1_Step15_sub42 : List BankStep := [
  .divGuard 6772 6771 4,
  .divGuard 6773 6772 5,
  .comb 6774 [(6598,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 4 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1)])],
  .comb 6775 [(5316,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub42 = true := by decide +kernel

def _p_Chart1_Step15_sub43 : List BankStep := [
  .comb 6776 [(6492,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 4 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 2 2)])],
  .comb 6777 [(5932,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 4 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 2 3 2)])],
  .comb 6778 [(5350,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 1 3 1)])],
  .comb 6779 [(5739,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 3 2),_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub43 = true := by decide +kernel

def _p_Chart1_Step15_sub44 : List BankStep := [
  .comb 6780 [(5740,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 1 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 5 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 3 3 2)])],
  .comb 6781 [(5943,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 5 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 3 2 1 3 1)])],
  .comb 6782 [(5968,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 3 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 2 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6783 [(5293,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub44 = true := by decide +kernel

def _p_Chart1_Step15_sub45 : List BankStep := [
  .comb 6784 [(5295,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 2 3 2)])],
  .comb 6785 [(5970,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 5 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 3 2 1)])],
  .comb 6786 [(5587,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 1 1 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 2 1)])],
  .comb 6787 [(5972,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 4 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 3 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub45 = true := by decide +kernel

def _p_Chart1_Step15_sub46 : List BankStep := [
  .comb 6788 [(5974,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 1 3 1)])],
  .comb 6789 [(5976,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 3 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 2 1)])],
  .comb 6790 [(5391,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6791 [(5392,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub46 = true := by decide +kernel

def _p_Chart1_Step15_sub47 : List BankStep := [
  .comb 6792 [(5798,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 1 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6793 [(5795,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 5 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 3 3 3)])],
  .comb 6794 [(5978,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 1 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 0 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 3 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 1)])],
  .comb 6795 [(5980,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub47 = true := by decide +kernel

def _p_Chart1_Step15_sub48 : List BankStep := [
  .comb 6796 [(5987,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 4 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 5 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1),_p_Chart1_Step15_tN 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 6 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 4 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 4 2 1 3 1),_p_Chart1_Step15_tN 1 (_p_Chart1_Step15_m3 1 3 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 1),_p_Chart1_Step15_tP 2 (_p_Chart1_Step15_m3 1 1 2 2 3 1)])],
  .comb 6797 [(6704,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 4 2 2 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 3 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 2 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 2 3 1)])],
  .comb 6798 [(6617,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 2)])],
  .comb 6799 [(6340,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub48 = true := by decide +kernel

def _p_Chart1_Step15_sub49 : List BankStep := [
  .comb 6800 [(5917,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 3 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 1 3 1)])],
  .comb 6801 [(5238,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6802 [(5920,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 4 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 4 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 3),_p_Chart1_Step15_tN 1 (_p_Chart1_Step15_m2 1 2 3 1)])],
  .comb 6803 [(5921,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 4 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 6 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 5 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 4 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 4 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 3 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub49 = true := by decide +kernel

def _p_Chart1_Step15_sub50 : List BankStep := [
  .comb 6804 [(5922,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 1)])],
  .comb 6805 [(5927,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 4 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6806 [(5930,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 4 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 2 1)])],
  .comb 6807 [(5934,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 3 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 1 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub50 = true := by decide +kernel

def _p_Chart1_Step15_sub51 : List BankStep := [
  .comb 6808 [(5936,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 1 3 1)])],
  .comb 6809 [(5938,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 1)])],
  .comb 6810 [(5352,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6811 [(5353,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub51 = true := by decide +kernel

def _p_Chart1_Step15_sub52 : List BankStep := [
  .comb 6812 [(5743,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6813 [(5745,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6814 [(5941,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 2 2 1 3 1)])],
  .comb 6815 [(5761,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 5 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub52 = true := by decide +kernel

def _p_Chart1_Step15_sub53 : List BankStep := [
  .comb 6816 [(5790,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 1 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m1 3 1)])],
  .comb 6817 [(5945,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 4 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 2 3 1)])],
  .comb 6818 [(5947,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 0 2 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6819 [(5948,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub53 = true := by decide +kernel

def _p_Chart1_Step15_sub54 : List BankStep := [
  .comb 6820 [(5950,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 2 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1)])],
  .comb 6821 [(5952,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 2 1)])],
  .comb 6822 [(5367,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6823 [(5368,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 2 3 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub54 = true := by decide +kernel

def _p_Chart1_Step15_sub55 : List BankStep := [
  .comb 6824 [(5955,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 4 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 0 1 1 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 3 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 1 3 2)])],
  .comb 6825 [(5961,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 2 1 1 2 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 0 1 1 2 2 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 2 1 3 1)])],
  .comb 6826 [(5780,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 0 1 1 1 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m2 1 2 3 1)])],
  .comb 6827 [(5962,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub55 = true := by decide +kernel

def _p_Chart1_Step15_sub56 : List BankStep := [
  .comb 6828 [(5969,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 1 3 1)])],
  .comb 6829 [(5791,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 3 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 1 2 1 3 3)])],
  .comb 6830 [(6587,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 4 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 4 2 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 6 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 4 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m2 1 4 2 2)])],
  .comb 6831 [(5971,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 4 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 3 2 2 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 3 2 1 3 4),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 3),_p_Chart1_Step15_tP 1 (_p_Chart1_Step15_m3 1 2 2 1 3 1),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 2 3 3),_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub56 = true := by decide +kernel

def _p_Chart1_Step15_sub57 : List BankStep := [
  .comb 6832 [(5895,[_p_Chart1_Step15_tN 0 _p_Chart1_Step15_m0]),(6773,[_p_Chart1_Step15_tN 0 (_p_Chart1_Step15_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step15_sub57 = true := by decide +kernel

def stepChunk15 : List BankStep := _p_Chart1_Step15_sub0 ++ _p_Chart1_Step15_sub1 ++ _p_Chart1_Step15_sub2 ++ _p_Chart1_Step15_sub3 ++ _p_Chart1_Step15_sub4 ++ _p_Chart1_Step15_sub5 ++ _p_Chart1_Step15_sub6 ++ _p_Chart1_Step15_sub7 ++ _p_Chart1_Step15_sub8 ++ _p_Chart1_Step15_sub9 ++ _p_Chart1_Step15_sub10 ++ _p_Chart1_Step15_sub11 ++ _p_Chart1_Step15_sub12 ++ _p_Chart1_Step15_sub13 ++ _p_Chart1_Step15_sub14 ++ _p_Chart1_Step15_sub15 ++ _p_Chart1_Step15_sub16 ++ _p_Chart1_Step15_sub17 ++ _p_Chart1_Step15_sub18 ++ _p_Chart1_Step15_sub19 ++ _p_Chart1_Step15_sub20 ++ _p_Chart1_Step15_sub21 ++ _p_Chart1_Step15_sub22 ++ _p_Chart1_Step15_sub23 ++ _p_Chart1_Step15_sub24 ++ _p_Chart1_Step15_sub25 ++ _p_Chart1_Step15_sub26 ++ _p_Chart1_Step15_sub27 ++ _p_Chart1_Step15_sub28 ++ _p_Chart1_Step15_sub29 ++ _p_Chart1_Step15_sub30 ++ _p_Chart1_Step15_sub31 ++ _p_Chart1_Step15_sub32 ++ _p_Chart1_Step15_sub33 ++ _p_Chart1_Step15_sub34 ++ _p_Chart1_Step15_sub35 ++ _p_Chart1_Step15_sub36 ++ _p_Chart1_Step15_sub37 ++ _p_Chart1_Step15_sub38 ++ _p_Chart1_Step15_sub39 ++ _p_Chart1_Step15_sub40 ++ _p_Chart1_Step15_sub41 ++ _p_Chart1_Step15_sub42 ++ _p_Chart1_Step15_sub43 ++ _p_Chart1_Step15_sub44 ++ _p_Chart1_Step15_sub45 ++ _p_Chart1_Step15_sub46 ++ _p_Chart1_Step15_sub47 ++ _p_Chart1_Step15_sub48 ++ _p_Chart1_Step15_sub49 ++ _p_Chart1_Step15_sub50 ++ _p_Chart1_Step15_sub51 ++ _p_Chart1_Step15_sub52 ++ _p_Chart1_Step15_sub53 ++ _p_Chart1_Step15_sub54 ++ _p_Chart1_Step15_sub55 ++ _p_Chart1_Step15_sub56 ++ _p_Chart1_Step15_sub57

theorem step15_ok : checkStepChunk bank (deg3Guards 1) stepChunk15 = true := by
  unfold stepChunk15 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
