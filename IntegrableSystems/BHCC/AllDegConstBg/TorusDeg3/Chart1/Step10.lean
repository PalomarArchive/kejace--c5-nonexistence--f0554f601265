module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step10_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step10_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step10_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step10_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step10_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step10_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step10_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step10_sub0 : List BankStep := [
  .comb 4643 [(4189,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 2)])],
  .comb 4644 [(4071,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4645 [(3968,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 2)])],
  .comb 4646 [(3941,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub0 = true := by decide +kernel

def _p_Chart1_Step10_sub1 : List BankStep := [
  .comb 4647 [(4060,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 1 3 1)])],
  .comb 4648 [(3598,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])],
  .comb 4649 [(4505,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 2)])],
  .comb 4650 [(4063,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub1 = true := by decide +kernel

def _p_Chart1_Step10_sub2 : List BankStep := [
  .comb 4651 [(4514,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 2)])],
  .comb 4652 [(3869,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 2 3 1)])],
  .comb 4653 [(3372,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4654 [(3605,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub2 = true := by decide +kernel

def _p_Chart1_Step10_sub3 : List BankStep := [
  .divGuard 4655 4654 0,
  .comb 4656 [(3946,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4657 [(4067,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 2 2 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4658 [(3988,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub3 = true := by decide +kernel

def _p_Chart1_Step10_sub4 : List BankStep := [
  .comb 4659 [(4571,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 4660 [(3950,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4661 [(4073,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 2 2 1 3 1)])],
  .comb 4662 [(3320,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub4 = true := by decide +kernel

def _p_Chart1_Step10_sub5 : List BankStep := [
  .comb 4663 [(3951,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 2 3 1)])],
  .comb 4664 [(4062,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4665 [(3867,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4666 [(3985,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub5 = true := by decide +kernel

def _p_Chart1_Step10_sub6 : List BankStep := [
  .comb 4667 [(3943,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4668 [(3519,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 2 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 1 3 2),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 2 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4669 [(3944,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 2)])],
  .comb 4670 [(4547,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub6 = true := by decide +kernel

def _p_Chart1_Step10_sub7 : List BankStep := [
  .comb 4671 [(4548,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4672 [(4144,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4673 [(2707,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])],
  .comb 4674 [(3542,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub7 = true := by decide +kernel

def _p_Chart1_Step10_sub8 : List BankStep := [
  .comb 4675 [(3543,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 2)])],
  .comb 4676 [(2905,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1)])],
  .comb 4677 [(3964,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 2 3 1)])],
  .comb 4678 [(4554,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub8 = true := by decide +kernel

def _p_Chart1_Step10_sub9 : List BankStep := [
  .comb 4679 [(4057,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4680 [(3754,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4681 [(3838,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4682 [(3395,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub9 = true := by decide +kernel

def _p_Chart1_Step10_sub10 : List BankStep := [
  .comb 4683 [(3396,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4684 [(2779,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4685 [(3344,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4183,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4686 [(4566,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4570,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub10 = true := by decide +kernel

def _p_Chart1_Step10_sub11 : List BankStep := [
  .comb 4687 [(4565,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4570,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])],
  .comb 4688 [(4686,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4687,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4689 [(4579,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4581,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4690 [(4578,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4581,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub11 = true := by decide +kernel

def _p_Chart1_Step10_sub12 : List BankStep := [
  .comb 4691 [(4689,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4690,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4692 [(4043,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 2 2 3 1)])],
  .comb 4693 [(4502,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2)])],
  .comb 4694 [(4613,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub12 = true := by decide +kernel

def _p_Chart1_Step10_sub13 : List BankStep := [
  .comb 4695 [(4622,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])],
  .comb 4696 [(4623,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4697 [(4624,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4698 [(4625,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub13 = true := by decide +kernel

def _p_Chart1_Step10_sub14 : List BankStep := [
  .comb 4699 [(3959,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4700 [(4669,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4701 [(4049,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 2 3 1)])],
  .comb 4702 [(3720,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub14 = true := by decide +kernel

def _p_Chart1_Step10_sub15 : List BankStep := [
  .comb 4703 [(3710,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 1 1)])],
  .comb 4704 [(4550,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4705 [(4492,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4706 [(3529,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub15 = true := by decide +kernel

def _p_Chart1_Step10_sub16 : List BankStep := [
  .comb 4707 [(4419,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4708 [(4583,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4709 [(4629,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 4710 [(4630,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub16 = true := by decide +kernel

def _p_Chart1_Step10_sub17 : List BankStep := [
  .comb 4711 [(4631,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1)])],
  .comb 4712 [(4677,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 2)])],
  .comb 4713 [(3546,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 2)])],
  .comb 4714 [(4603,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub17 = true := by decide +kernel

def _p_Chart1_Step10_sub18 : List BankStep := [
  .comb 4715 [(4593,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4716 [(4621,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4219,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])],
  .comb 4717 [(4510,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2)])],
  .comb 4718 [(4431,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub18 = true := by decide +kernel

def _p_Chart1_Step10_sub19 : List BankStep := [
  .comb 4719 [(3961,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4720 [(4608,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 2)])],
  .comb 4721 [(3405,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4722 [(4609,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub19 = true := by decide +kernel

def _p_Chart1_Step10_sub20 : List BankStep := [
  .comb 4723 [(4439,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4724 [(4099,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 3 2)])],
  .comb 4725 [(3260,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3679,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 3 1)])],
  .comb 4726 [(3655,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub20 = true := by decide +kernel

def _p_Chart1_Step10_sub21 : List BankStep := [
  .comb 4727 [(3671,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4728 [(4217,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 1 1)])],
  .comb 4729 [(4451,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])],
  .comb 4730 [(4250,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub21 = true := by decide +kernel

def _p_Chart1_Step10_sub22 : List BankStep := [
  .comb 4731 [(4237,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4732 [(2799,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])],
  .comb 4733 [(3678,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4734 [(2802,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub22 = true := by decide +kernel

def _p_Chart1_Step10_sub23 : List BankStep := [
  .comb 4735 [(4056,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4736 [(3669,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3121,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 2 3 1)])],
  .comb 4737 [(4604,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4738 [(4434,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub23 = true := by decide +kernel

def _p_Chart1_Step10_sub24 : List BankStep := [
  .comb 4739 [(4705,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4740 [(4734,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 1)])],
  .comb 4741 [(4611,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])],
  .comb 4742 [(4693,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub24 = true := by decide +kernel

def _p_Chart1_Step10_sub25 : List BankStep := [
  .comb 4743 [(4694,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 2 2 1)])],
  .comb 4744 [(3159,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])],
  .comb 4745 [(3674,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0])],
  .divGuard 4746 4745 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub25 = true := by decide +kernel

def _p_Chart1_Step10_sub26 : List BankStep := [
  .comb 4747 [(4615,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4748 [(4616,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4749 [(4617,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4750 [(4708,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub26 = true := by decide +kernel

def _p_Chart1_Step10_sub27 : List BankStep := [
  .comb 4751 [(4715,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 4752 [(4716,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4753 [(4695,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])],
  .comb 4754 [(4696,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub27 = true := by decide +kernel

def _p_Chart1_Step10_sub28 : List BankStep := [
  .comb 4755 [(4697,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4756 [(4698,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4757 [(4704,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4758 [(4473,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub28 = true := by decide +kernel

def _p_Chart1_Step10_sub29 : List BankStep := [
  .comb 4759 [(4709,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 2)])],
  .comb 4760 [(4710,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 4761 [(4711,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 2 3 1)])],
  .comb 4762 [(4633,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub29 = true := by decide +kernel

def _p_Chart1_Step10_sub30 : List BankStep := [
  .comb 4763 [(4634,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4764 [(4635,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4765 [(4703,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4726,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 1 1)])],
  .comb 4766 [(4692,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub30 = true := by decide +kernel

def _p_Chart1_Step10_sub31 : List BankStep := [
  .comb 4767 [(4645,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])],
  .comb 4768 [(4136,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])],
  .comb 4769 [(4649,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 1 2)])],
  .comb 4770 [(4137,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub31 = true := by decide +kernel

def _p_Chart1_Step10_sub32 : List BankStep := [
  .comb 4771 [(4138,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4772 [(4513,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4773 [(3883,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4774 [(3751,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub32 = true := by decide +kernel

def _p_Chart1_Step10_sub33 : List BankStep := [
  .comb 4775 [(4700,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4776 [(4490,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4777 [(4670,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4778 [(3917,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub33 = true := by decide +kernel

def _p_Chart1_Step10_sub34 : List BankStep := [
  .comb 4779 [(3885,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4780 [(4036,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 2 3 1)])],
  .comb 4781 [(3527,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 2 2 1 3 1)])],
  .comb 4782 [(4564,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub34 = true := by decide +kernel

def _p_Chart1_Step10_sub35 : List BankStep := [
  .comb 4783 [(4576,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 4784 [(4577,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4785 [(4299,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4786 [(4618,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub35 = true := by decide +kernel

def _p_Chart1_Step10_sub36 : List BankStep := [
  .comb 4787 [(4145,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 2)])],
  .comb 4788 [(4146,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 4789 [(3887,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 1 1)])],
  .comb 4790 [(4147,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub36 = true := by decide +kernel

def _p_Chart1_Step10_sub37 : List BankStep := [
  .comb 4791 [(3888,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 1 2)])],
  .comb 4792 [(4180,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4793 [(4712,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 2)])],
  .comb 4794 [(4305,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub37 = true := by decide +kernel

def _p_Chart1_Step10_sub38 : List BankStep := [
  .comb 4795 [(4555,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 2)])],
  .comb 4796 [(4678,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2)])],
  .comb 4797 [(4713,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 2)])],
  .comb 4798 [(4691,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub38 = true := by decide +kernel

def _p_Chart1_Step10_sub39 : List BankStep := [
  .comb 4799 [(4534,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 2 2 1 3 1)])],
  .comb 4800 [(3877,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 2 2 3 1)])],
  .comb 4801 [(4592,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4728,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])],
  .comb 4802 [(4504,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub39 = true := by decide +kernel

def _p_Chart1_Step10_sub40 : List BankStep := [
  .comb 4803 [(4488,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4804 [(2993,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4805 [(3175,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 1)])],
  .comb 4806 [(4584,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub40 = true := by decide +kernel

def _p_Chart1_Step10_sub41 : List BankStep := [
  .comb 4807 [(4104,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4808 [(4041,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4809 [(3553,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4810 [(4596,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(2920,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub41 = true := by decide +kernel

def _p_Chart1_Step10_sub42 : List BankStep := [
  .comb 4811 [(2865,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 4812 [(4636,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4813 [(2489,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4814 [(4506,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub42 = true := by decide +kernel

def _p_Chart1_Step10_sub43 : List BankStep := [
  .comb 4815 [(3570,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4816 [(3571,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4817 [(4487,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4818 [(3572,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub43 = true := by decide +kernel

def _p_Chart1_Step10_sub44 : List BankStep := [
  .comb 4819 [(3573,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 1 1)])],
  .comb 4820 [(3574,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4821 [(4560,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4822 [(3577,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub44 = true := by decide +kernel

def _p_Chart1_Step10_sub45 : List BankStep := [
  .comb 4823 [(3341,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4824 [(3342,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4825 [(4519,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 2 3 1)])],
  .comb 4826 [(3579,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub45 = true := by decide +kernel

def _p_Chart1_Step10_sub46 : List BankStep := [
  .comb 4827 [(3580,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4828 [(2484,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4829 [(3581,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4830 [(2809,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub46 = true := by decide +kernel

def _p_Chart1_Step10_sub47 : List BankStep := [
  .comb 4831 [(4643,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4832 [(3584,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 1 1)])],
  .comb 4833 [(4536,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 2 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4834 [(3992,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub47 = true := by decide +kernel

def _p_Chart1_Step10_sub48 : List BankStep := [
  .comb 4835 [(3586,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(3321,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4836 [(4436,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4837 [(3829,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4838 [(4830,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub48 = true := by decide +kernel

def _p_Chart1_Step10_sub49 : List BankStep := [
  .comb 4839 [(4647,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])],
  .comb 4840 [(4769,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4841 [(4818,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 1 1)])],
  .divGuard 4842 4841 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub49 = true := by decide +kernel

def _p_Chart1_Step10_sub50 : List BankStep := [
  .comb 4843 [(3371,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])],
  .comb 4844 [(4653,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])],
  .comb 4845 [(4656,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 2)])],
  .comb 4846 [(4657,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub50 = true := by decide +kernel

def _p_Chart1_Step10_sub51 : List BankStep := [
  .comb 4847 [(3578,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])],
  .divGuard 4848 4847 0,
  .divGuard 4849 4848 1,
  .comb 4850 [(4658,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub51 = true := by decide +kernel

def _p_Chart1_Step10_sub52 : List BankStep := [
  .comb 4851 [(4659,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4852 [(4572,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])],
  .comb 4853 [(4662,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .divGuard 4854 4853 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub52 = true := by decide +kernel

def _p_Chart1_Step10_sub53 : List BankStep := [
  .comb 4855 [(4664,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4856 [(4665,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4857 [(4666,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 1)])],
  .comb 4858 [(4667,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub53 = true := by decide +kernel

def _p_Chart1_Step10_sub54 : List BankStep := [
  .comb 4859 [(4773,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4860 [(4626,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4861 [(4470,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4862 [(4674,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub54 = true := by decide +kernel

def _p_Chart1_Step10_sub55 : List BankStep := [
  .comb 4863 [(4675,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 2)])],
  .comb 4864 [(4676,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1)])],
  .comb 4865 [(4632,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m2 0 2 2 1)])],
  .comb 4866 [(4679,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub55 = true := by decide +kernel

def _p_Chart1_Step10_sub56 : List BankStep := [
  .divGuard 4867 4866 1,
  .comb 4868 [(4682,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4869 [(4683,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4870 [(4684,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub56 = true := by decide +kernel

def _p_Chart1_Step10_sub57 : List BankStep := [
  .comb 4871 [(3769,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4872 [(4685,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4826,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4873 [(4114,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4874 [(4115,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub57 = true := by decide +kernel

def _p_Chart1_Step10_sub58 : List BankStep := [
  .comb 4875 [(3813,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4876 [(4776,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4877 [(2588,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 1 1)])],
  .comb 4878 [(4122,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub58 = true := by decide +kernel

def _p_Chart1_Step10_sub59 : List BankStep := [
  .comb 4879 [(4501,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4880 [(4772,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4881 [(2953,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])],
  .comb 4882 [(4127,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub59 = true := by decide +kernel

def _p_Chart1_Step10_sub60 : List BankStep := [
  .comb 4883 [(3560,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])],
  .divGuard 4884 4883 1,
  .comb 4885 [(3561,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])],
  .divGuard 4886 4885 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub60 = true := by decide +kernel

def _p_Chart1_Step10_sub61 : List BankStep := [
  .comb 4887 [(4128,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 1 1 2 2 3 1)])],
  .comb 4888 [(4129,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m3 1 2 2 1 3 1)])],
  .comb 4889 [(4782,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])],
  .comb 4890 [(4783,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub61 = true := by decide +kernel

def _p_Chart1_Step10_sub62 : List BankStep := [
  .comb 4891 [(4784,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4892 [(4801,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 1 1 2 1)])],
  .comb 4893 [(4768,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])],
  .comb 4894 [(4770,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub62 = true := by decide +kernel

def _p_Chart1_Step10_sub63 : List BankStep := [
  .comb 4895 [(4771,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4896 [(4034,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4897 [(4141,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4898 [(4777,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub63 = true := by decide +kernel

def _p_Chart1_Step10_sub64 : List BankStep := [
  .comb 4899 [(4401,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 1)])],
  .comb 4900 [(4787,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 2)])],
  .comb 4901 [(4788,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 4902 [(4790,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub64 = true := by decide +kernel

def _p_Chart1_Step10_sub65 : List BankStep := [
  .comb 4903 [(4795,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m2 0 1 2 2)])],
  .comb 4904 [(4796,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m2 0 1 1 2)])],
  .comb 4905 [(4150,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4906 [(4151,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub65 = true := by decide +kernel

def _p_Chart1_Step10_sub66 : List BankStep := [
  .comb 4907 [(4152,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4908 [(4154,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4140,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])],
  .divGuard 4909 4908 1,
  .comb 4910 [(4873,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub66 = true := by decide +kernel

def _p_Chart1_Step10_sub67 : List BankStep := [
  .comb 4911 [(4774,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4912 [(4117,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 1 1)])],
  .comb 4913 [(3812,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4914 [(4804,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub67 = true := by decide +kernel

def _p_Chart1_Step10_sub68 : List BankStep := [
  .comb 4915 [(4807,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 2)])],
  .comb 4916 [(4808,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4917 [(4878,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 2),_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])],
  .comb 4918 [(4766,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub68 = true := by decide +kernel

def _p_Chart1_Step10_sub69 : List BankStep := [
  .comb 4919 [(4059,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])],
  .comb 4920 [(4091,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4921 [(4030,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4922 [(4880,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub69 = true := by decide +kernel

def _p_Chart1_Step10_sub70 : List BankStep := [
  .comb 4923 [(4729,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4924 [(4881,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])],
  .comb 4925 [(4882,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 4926 [(4888,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub70 = true := by decide +kernel

def _p_Chart1_Step10_sub71 : List BankStep := [
  .comb 4927 [(4778,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 2 1 3 2)])],
  .comb 4928 [(4779,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 2 2 1 3 1)])],
  .comb 4929 [(4780,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 2 3 1)])],
  .comb 4930 [(4131,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub71 = true := by decide +kernel

def _p_Chart1_Step10_sub72 : List BankStep := [
  .comb 4931 [(4890,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 4932 [(4800,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 2 2 1 3 1)])],
  .comb 4933 [(4135,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 2 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4934 [(4893,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub72 = true := by decide +kernel

def _p_Chart1_Step10_sub73 : List BankStep := [
  .comb 4935 [(4895,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])],
  .comb 4936 [(4139,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4937 [(4896,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4938 [(4546,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub73 = true := by decide +kernel

def _p_Chart1_Step10_sub74 : List BankStep := [
  .comb 4939 [(4775,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4940 [(4628,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4941 [(4758,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4942 [(4900,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub74 = true := by decide +kernel

def _p_Chart1_Step10_sub75 : List BankStep := [
  .comb 4943 [(4901,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 2 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 4944 [(4902,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 1 1 2 2 2 3 1)])],
  .comb 4945 [(4793,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 2)])],
  .comb 4946 [(4903,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub75 = true := by decide +kernel

def _p_Chart1_Step10_sub76 : List BankStep := [
  .comb 4947 [(4905,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 1)])],
  .comb 4948 [(4906,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 4949 [(4907,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4909,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4950 [(3686,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub76 = true := by decide +kernel

def _p_Chart1_Step10_sub77 : List BankStep := [
  .comb 4951 [(4914,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4952 [(3700,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4953 [(4809,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4954 [(4942,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub77 = true := by decide +kernel

def _p_Chart1_Step10_sub78 : List BankStep := [
  .comb 4955 [(4925,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 4956 [(4699,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4957 [(4887,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4958 [(4701,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub78 = true := by decide +kernel

def _p_Chart1_Step10_sub79 : List BankStep := [
  .comb 4959 [(4731,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4960 [(4516,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(4948,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 1)])],
  .comb 4961 [(3685,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])],
  .comb 4962 [(3827,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub79 = true := by decide +kernel

def _p_Chart1_Step10_sub80 : List BankStep := [
  .comb 4963 [(4639,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 0 1)])],
  .comb 4964 [(3430,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4965 [(3994,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 2 1 3 1)])],
  .comb 4966 [(4834,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub80 = true := by decide +kernel

def _p_Chart1_Step10_sub81 : List BankStep := [
  .comb 4967 [(4612,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 2 3 1)])],
  .comb 4968 [(4839,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 1)])],
  .comb 4969 [(4507,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 2)])],
  .comb 4970 [(3626,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub81 = true := by decide +kernel

def _p_Chart1_Step10_sub82 : List BankStep := [
  .divGuard 4971 4970 0,
  .comb 4972 [(4509,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 2)])],
  .comb 4973 [(4843,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 4974 [(3628,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub82 = true := by decide +kernel

def _p_Chart1_Step10_sub83 : List BankStep := [
  .divGuard 4975 4974 0,
  .comb 4976 [(4845,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4977 [(4846,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 2 2 1)])],
  .comb 4978 [(4850,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 2 1 1 2 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub83 = true := by decide +kernel

def _p_Chart1_Step10_sub84 : List BankStep := [
  .comb 4979 [(4852,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 4980 [(4663,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 3 2)])],
  .comb 4981 [(3993,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 4982 [(4855,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub84 = true := by decide +kernel

def _p_Chart1_Step10_sub85 : List BankStep := [
  .comb 4983 [(4857,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4984 [(4858,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])],
  .comb 4985 [(4859,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 4986 [(4627,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub85 = true := by decide +kernel

def _p_Chart1_Step10_sub86 : List BankStep := [
  .comb 4987 [(4940,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 4988 [(4757,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 2 2)])],
  .comb 4989 [(4862,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 4990 [(4863,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub86 = true := by decide +kernel

def _p_Chart1_Step10_sub87 : List BankStep := [
  .comb 4991 [(4864,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1)])],
  .comb 4992 [(4865,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 2)])],
  .comb 4993 [(3549,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 1 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 2)])],
  .comb 4994 [(4867,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub87 = true := by decide +kernel

def _p_Chart1_Step10_sub88 : List BankStep := [
  .divGuard 4995 4994 2,
  .comb 4996 [(4868,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 4997 [(4869,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 4998 [(4870,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub88 = true := by decide +kernel

def _p_Chart1_Step10_sub89 : List BankStep := [
  .comb 4999 [(4872,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4673,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .divGuard 5000 4999 0,
  .comb 5001 [(4702,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 1 1)])],
  .comb 5002 [(3784,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub89 = true := by decide +kernel

def _p_Chart1_Step10_sub90 : List BankStep := [
  .comb 5003 [(4606,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 0 1)])],
  .comb 5004 [(4719,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 5005 [(3194,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m1 3 1)])],
  .comb 5006 [(4052,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub90 = true := by decide +kernel

def _p_Chart1_Step10_sub91 : List BankStep := [
  .comb 5007 [(4096,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m1 3 2)])],
  .comb 5008 [(4735,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 2 1 3 1)])],
  .comb 5009 [(4741,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 1 2),_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m3 0 1 2 1 3 1)])],
  .comb 5010 [(4967,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub91 = true := by decide +kernel

def _p_Chart1_Step10_sub92 : List BankStep := [
  .comb 5011 [(4742,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 1)])],
  .comb 5012 [(4157,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 5013 [(4046,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 1)])],
  .comb 5014 [(4452,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub92 = true := by decide +kernel

def _p_Chart1_Step10_sub93 : List BankStep := [
  .comb 5015 [(4956,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 1 1 2 1 3 2)])],
  .comb 5016 [(4958,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 1 1 2 2 3 1)])],
  .comb 5017 [(4744,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 1 3 1)])],
  .comb 5018 [(3550,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub93 = true := by decide +kernel

def _p_Chart1_Step10_sub94 : List BankStep := [
  .divGuard 5019 5018 2,
  .divGuard 5020 5019 3,
  .comb 5021 [(4747,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 1 3 2)])],
  .comb 5022 [(4748,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m3 0 1 1 2 3 1),_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub94 = true := by decide +kernel

def _p_Chart1_Step10_sub95 : List BankStep := [
  .comb 5023 [(4749,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 2 2 1 3 1)])],
  .comb 5024 [(4619,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 3 2)])],
  .comb 5025 [(4751,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m3 0 1 1 1 2 2)])],
  .comb 5026 [(4753,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub95 = true := by decide +kernel

def _p_Chart1_Step10_sub96 : List BankStep := [
  .comb 5027 [(4754,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 1 1 1 2 2 3 1)])],
  .comb 5028 [(4756,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 1)])],
  .comb 5029 [(4938,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 5030 [(4939,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub96 = true := by decide +kernel

def _p_Chart1_Step10_sub97 : List BankStep := [
  .comb 5031 [(4899,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 2 1)])],
  .comb 5032 [(4672,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 3 1)])],
  .comb 5033 [(4759,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 1 1 2 2 1 3 2)])],
  .comb 5034 [(4760,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub97 = true := by decide +kernel

def _p_Chart1_Step10_sub98 : List BankStep := [
  .comb 5035 [(4761,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m4 0 2 1 1 2 2 3 1)])],
  .comb 5036 [(4945,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 1 1 3 2)])],
  .comb 5037 [(4946,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 1 2 2)])],
  .comb 5038 [(4797,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 1 (_p_Chart1_Step10_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub98 = true := by decide +kernel

def _p_Chart1_Step10_sub99 : List BankStep := [
  .comb 5039 [(4762,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 1 2 3 1)])],
  .comb 5040 [(4763,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 1)])],
  .comb 5041 [(4764,[_p_Chart1_Step10_tN 0 _p_Chart1_Step10_m0]),(3551,[_p_Chart1_Step10_tP 1 (_p_Chart1_Step10_m2 0 1 2 1)])],
  .comb 5042 [(4163,[_p_Chart1_Step10_tP 1 _p_Chart1_Step10_m0]),(4886,[_p_Chart1_Step10_tN 0 (_p_Chart1_Step10_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step10_sub99 = true := by decide +kernel

def stepChunk10 : List BankStep := _p_Chart1_Step10_sub0 ++ _p_Chart1_Step10_sub1 ++ _p_Chart1_Step10_sub2 ++ _p_Chart1_Step10_sub3 ++ _p_Chart1_Step10_sub4 ++ _p_Chart1_Step10_sub5 ++ _p_Chart1_Step10_sub6 ++ _p_Chart1_Step10_sub7 ++ _p_Chart1_Step10_sub8 ++ _p_Chart1_Step10_sub9 ++ _p_Chart1_Step10_sub10 ++ _p_Chart1_Step10_sub11 ++ _p_Chart1_Step10_sub12 ++ _p_Chart1_Step10_sub13 ++ _p_Chart1_Step10_sub14 ++ _p_Chart1_Step10_sub15 ++ _p_Chart1_Step10_sub16 ++ _p_Chart1_Step10_sub17 ++ _p_Chart1_Step10_sub18 ++ _p_Chart1_Step10_sub19 ++ _p_Chart1_Step10_sub20 ++ _p_Chart1_Step10_sub21 ++ _p_Chart1_Step10_sub22 ++ _p_Chart1_Step10_sub23 ++ _p_Chart1_Step10_sub24 ++ _p_Chart1_Step10_sub25 ++ _p_Chart1_Step10_sub26 ++ _p_Chart1_Step10_sub27 ++ _p_Chart1_Step10_sub28 ++ _p_Chart1_Step10_sub29 ++ _p_Chart1_Step10_sub30 ++ _p_Chart1_Step10_sub31 ++ _p_Chart1_Step10_sub32 ++ _p_Chart1_Step10_sub33 ++ _p_Chart1_Step10_sub34 ++ _p_Chart1_Step10_sub35 ++ _p_Chart1_Step10_sub36 ++ _p_Chart1_Step10_sub37 ++ _p_Chart1_Step10_sub38 ++ _p_Chart1_Step10_sub39 ++ _p_Chart1_Step10_sub40 ++ _p_Chart1_Step10_sub41 ++ _p_Chart1_Step10_sub42 ++ _p_Chart1_Step10_sub43 ++ _p_Chart1_Step10_sub44 ++ _p_Chart1_Step10_sub45 ++ _p_Chart1_Step10_sub46 ++ _p_Chart1_Step10_sub47 ++ _p_Chart1_Step10_sub48 ++ _p_Chart1_Step10_sub49 ++ _p_Chart1_Step10_sub50 ++ _p_Chart1_Step10_sub51 ++ _p_Chart1_Step10_sub52 ++ _p_Chart1_Step10_sub53 ++ _p_Chart1_Step10_sub54 ++ _p_Chart1_Step10_sub55 ++ _p_Chart1_Step10_sub56 ++ _p_Chart1_Step10_sub57 ++ _p_Chart1_Step10_sub58 ++ _p_Chart1_Step10_sub59 ++ _p_Chart1_Step10_sub60 ++ _p_Chart1_Step10_sub61 ++ _p_Chart1_Step10_sub62 ++ _p_Chart1_Step10_sub63 ++ _p_Chart1_Step10_sub64 ++ _p_Chart1_Step10_sub65 ++ _p_Chart1_Step10_sub66 ++ _p_Chart1_Step10_sub67 ++ _p_Chart1_Step10_sub68 ++ _p_Chart1_Step10_sub69 ++ _p_Chart1_Step10_sub70 ++ _p_Chart1_Step10_sub71 ++ _p_Chart1_Step10_sub72 ++ _p_Chart1_Step10_sub73 ++ _p_Chart1_Step10_sub74 ++ _p_Chart1_Step10_sub75 ++ _p_Chart1_Step10_sub76 ++ _p_Chart1_Step10_sub77 ++ _p_Chart1_Step10_sub78 ++ _p_Chart1_Step10_sub79 ++ _p_Chart1_Step10_sub80 ++ _p_Chart1_Step10_sub81 ++ _p_Chart1_Step10_sub82 ++ _p_Chart1_Step10_sub83 ++ _p_Chart1_Step10_sub84 ++ _p_Chart1_Step10_sub85 ++ _p_Chart1_Step10_sub86 ++ _p_Chart1_Step10_sub87 ++ _p_Chart1_Step10_sub88 ++ _p_Chart1_Step10_sub89 ++ _p_Chart1_Step10_sub90 ++ _p_Chart1_Step10_sub91 ++ _p_Chart1_Step10_sub92 ++ _p_Chart1_Step10_sub93 ++ _p_Chart1_Step10_sub94 ++ _p_Chart1_Step10_sub95 ++ _p_Chart1_Step10_sub96 ++ _p_Chart1_Step10_sub97 ++ _p_Chart1_Step10_sub98 ++ _p_Chart1_Step10_sub99

theorem step10_ok : checkStepChunk bank (deg3Guards 1) stepChunk10 = true := by
  unfold stepChunk10 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
