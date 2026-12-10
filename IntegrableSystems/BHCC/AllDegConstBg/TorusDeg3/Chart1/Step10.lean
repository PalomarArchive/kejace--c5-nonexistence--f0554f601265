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
  .comb 4643 [(4189,[tN 0 m0]),(4183,[tN 0 (m1 2 2)])],
  .comb 4644 [(4071,[tN 0 m0]),(4183,[tP 1 (m2 0 1 2 1)])],
  .comb 4645 [(3968,[tN 0 m0]),(4183,[tN 0 (m2 0 1 2 2)])],
  .comb 4646 [(3941,[tN 0 m0]),(4183,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 4647 [(4060,[tN 0 m0]),(4183,[tP 1 (m2 0 1 1 2),tN 0 (m3 0 1 1 1 2 1),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4648 [(3598,[tN 0 m0]),(4183,[tP 1 m0])],
  .comb 4649 [(4505,[tN 0 m0]),(4183,[tP 1 (m2 0 1 2 2)])],
  .comb 4650 [(4063,[tN 0 m0]),(4183,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 4651 [(4514,[tN 0 m0]),(4183,[tN 0 (m1 2 2)])],
  .comb 4652 [(3869,[tN 0 m0]),(4183,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4653 [(3372,[tN 0 m0]),(4183,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4654 [(3605,[tN 0 m0]),(4183,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 4655 4654 0,
  .comb 4656 [(3946,[tN 0 m0]),(4183,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4657 [(4067,[tN 0 m0]),(4183,[tN 0 (m3 0 1 1 2 2 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4658 [(3988,[tN 0 m0]),(4183,[tN 0 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 4659 [(4571,[tN 0 m0]),(4183,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4660 [(3950,[tN 0 m0]),(4183,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4661 [(4073,[tN 0 m0]),(4183,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4662 [(3320,[tN 0 m0]),(4183,[tP 1 (m2 0 1 1 1),tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 4663 [(3951,[tN 0 m0]),(4183,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4664 [(4062,[tN 0 m0]),(4183,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4665 [(3867,[tN 0 m0]),(4183,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4666 [(3985,[tN 0 m0]),(4183,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 4667 [(3943,[tN 0 m0]),(4183,[tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4668 [(3519,[tN 0 m0]),(4183,[tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2),tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4669 [(3944,[tN 0 m0]),(4183,[tP 1 (m1 2 2)])],
  .comb 4670 [(4547,[tN 0 m0]),(4183,[tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 4671 [(4548,[tN 0 m0]),(4183,[tP 1 (m2 1 1 3 1)])],
  .comb 4672 [(4144,[tN 0 m0]),(4183,[tP 1 (m2 1 1 3 1)])],
  .comb 4673 [(2707,[tN 0 m0]),(4183,[tP 1 m0])],
  .comb 4674 [(3542,[tN 0 m0]),(4183,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 4675 [(3543,[tN 0 m0]),(4183,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4676 [(2905,[tN 0 m0]),(4183,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4677 [(3964,[tN 0 m0]),(4183,[tP 1 (m2 2 2 3 1)])],
  .comb 4678 [(4554,[tN 0 m0]),(4183,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 4679 [(4057,[tN 0 m0]),(4183,[tP 1 (m2 1 1 3 1)])],
  .comb 4680 [(3754,[tN 0 m0]),(4183,[tP 1 (m2 2 1 3 1)])],
  .comb 4681 [(3838,[tN 0 m0]),(4183,[tP 1 (m1 2 1)])],
  .comb 4682 [(3395,[tN 0 m0]),(4183,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 4683 [(3396,[tN 0 m0]),(4183,[tP 1 (m2 0 1 2 1)])],
  .comb 4684 [(2779,[tN 0 m0]),(4183,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4685 [(3344,[tN 0 m0]),(4183,[tP 1 (m2 0 1 1 1),tN 0 (m2 0 1 2 1)])],
  .comb 4686 [(4566,[tN 0 m0]),(4570,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 4687 [(4565,[tN 0 m0]),(4570,[tP 1 m0])],
  .comb 4688 [(4686,[tP 1 m0]),(4687,[tN 0 (m2 0 1 3 1)])],
  .comb 4689 [(4579,[tN 0 m0]),(4581,[tN 0 (m2 2 1 3 1)])],
  .comb 4690 [(4578,[tN 0 m0]),(4581,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 4691 [(4689,[tN 0 m0]),(4690,[tP 1 (m2 2 1 3 1)])],
  .comb 4692 [(4043,[tP 1 m0]),(4219,[tN 0 (m2 2 2 3 1)])],
  .comb 4693 [(4502,[tP 1 m0]),(4219,[tP 1 (m2 0 1 1 2)])],
  .comb 4694 [(4613,[tP 1 m0]),(4219,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 4695 [(4622,[tP 1 m0]),(4219,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4696 [(4623,[tP 1 m0]),(4219,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4697 [(4624,[tP 1 m0]),(4219,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4698 [(4625,[tP 1 m0]),(4219,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 4699 [(3959,[tP 1 m0]),(4219,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4700 [(4669,[tP 1 m0]),(4219,[tP 1 (m2 2 1 3 1)])],
  .comb 4701 [(4049,[tP 1 m0]),(4219,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4702 [(3720,[tP 1 m0]),(4219,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 4703 [(3710,[tP 1 m0]),(4219,[tP 1 (m1 1 1)])],
  .comb 4704 [(4550,[tP 1 m0]),(4219,[tP 1 (m2 0 1 2 1)])],
  .comb 4705 [(4492,[tP 1 m0]),(4219,[tP 1 (m1 0 1)])],
  .comb 4706 [(3529,[tP 1 m0]),(4219,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 4707 [(4419,[tP 1 m0]),(4219,[tN 0 (m1 2 1)])],
  .comb 4708 [(4583,[tP 1 m0]),(4219,[tN 1 (m3 0 1 1 2 2 1)])],
  .comb 4709 [(4629,[tP 1 m0]),(4219,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4710 [(4630,[tP 1 m0]),(4219,[tN 0 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 4711 [(4631,[tP 1 m0]),(4219,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4712 [(4677,[tP 1 m0]),(4219,[tP 1 (m2 2 1 3 2)])],
  .comb 4713 [(3546,[tP 1 m0]),(4219,[tP 1 (m2 2 1 3 2)])],
  .comb 4714 [(4603,[tP 1 m0]),(4219,[tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 4715 [(4593,[tP 1 m0]),(4219,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4716 [(4621,[tP 1 m0]),(4219,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4717 [(4510,[tP 1 m0]),(3679,[tP 1 (m2 0 1 1 2)])],
  .comb 4718 [(4431,[tP 1 m0]),(3679,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 4719 [(3961,[tP 1 m0]),(3679,[tP 1 (m1 3 1)])],
  .comb 4720 [(4608,[tP 1 m0]),(3679,[tN 0 (m2 0 1 3 2)])],
  .comb 4721 [(3405,[tP 1 m0]),(3679,[tP 1 (m2 1 1 2 1)])],
  .comb 4722 [(4609,[tP 1 m0]),(3679,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 4723 [(4439,[tP 1 m0]),(3679,[tP 1 (m1 2 1)])],
  .comb 4724 [(4099,[tP 1 m0]),(3679,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 4725 [(3260,[tP 1 m0]),(3679,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 4726 [(3655,[tP 1 m0]),(3121,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 4727 [(3671,[tP 1 m0]),(3121,[tN 0 (m1 0 1)])],
  .comb 4728 [(4217,[tP 1 m0]),(3121,[tN 0 (m1 1 1)])],
  .comb 4729 [(4451,[tP 1 m0]),(3121,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4730 [(4250,[tP 1 m0]),(3121,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 4731 [(4237,[tP 1 m0]),(3121,[tP 2 (m3 1 1 2 1 3 2)])],
  .comb 4732 [(2799,[tP 1 m0]),(3121,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4733 [(3678,[tP 1 m0]),(3121,[tN 0 (m2 0 1 3 1)])],
  .comb 4734 [(2802,[tP 1 m0]),(3121,[tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 4735 [(4056,[tP 1 m0]),(3121,[tN 0 (m1 3 1)])],
  .comb 4736 [(3669,[tP 1 m0]),(3121,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 4737 [(4604,[tP 1 m0]),(4726,[tP 1 (m1 3 1)])],
  .comb 4738 [(4434,[tP 1 m0]),(4726,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 4739 [(4705,[tP 1 m0]),(4726,[tP 1 (m1 0 1)])],
  .comb 4740 [(4734,[tP 1 m0]),(4726,[tP 1 (m2 0 1 1 1)])],
  .comb 4741 [(4611,[tP 1 m0]),(4726,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4742 [(4693,[tP 1 m0]),(4726,[tP 1 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 4743 [(4694,[tP 1 m0]),(4726,[tP 1 (m2 1 2 2 1)])],
  .comb 4744 [(3159,[tP 1 m0]),(4726,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4745 [(3674,[tP 1 m0]),(4726,[tN 0 m0])],
  .divGuard 4746 4745 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 4747 [(4615,[tP 1 m0]),(4726,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4748 [(4616,[tP 1 m0]),(4726,[tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4749 [(4617,[tP 1 m0]),(4726,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4750 [(4708,[tP 1 m0]),(4726,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 4751 [(4715,[tP 1 m0]),(4726,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4752 [(4716,[tP 1 m0]),(4726,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4753 [(4695,[tP 1 m0]),(4726,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4754 [(4696,[tP 1 m0]),(4726,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 4755 [(4697,[tP 1 m0]),(4726,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4756 [(4698,[tP 1 m0]),(4726,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4757 [(4704,[tP 1 m0]),(4726,[tP 1 (m2 0 1 2 1)])],
  .comb 4758 [(4473,[tP 1 m0]),(4726,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 4759 [(4709,[tP 1 m0]),(4726,[tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4760 [(4710,[tP 1 m0]),(4726,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4761 [(4711,[tP 1 m0]),(4726,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4762 [(4633,[tP 1 m0]),(4726,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 4763 [(4634,[tP 1 m0]),(4726,[tN 0 (m2 1 1 3 1)])],
  .comb 4764 [(4635,[tP 1 m0]),(4726,[tP 1 (m2 1 1 2 1)])],
  .comb 4765 [(4703,[tP 1 m0]),(4726,[tP 1 (m1 1 1)])],
  .comb 4766 [(4692,[tN 0 m0]),(4728,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 4767 [(4645,[tN 0 m0]),(4728,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4768 [(4136,[tN 0 m0]),(4728,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4769 [(4649,[tN 0 m0]),(4728,[tN 0 (m2 0 1 1 2)])],
  .comb 4770 [(4137,[tN 0 m0]),(4728,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 4771 [(4138,[tN 0 m0]),(4728,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4772 [(4513,[tN 0 m0]),(4728,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4773 [(3883,[tN 0 m0]),(4728,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4774 [(3751,[tN 0 m0]),(4728,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 4775 [(4700,[tN 0 m0]),(4728,[tP 1 (m2 2 1 3 1)])],
  .comb 4776 [(4490,[tN 0 m0]),(4728,[tN 0 (m1 0 1)])],
  .comb 4777 [(4670,[tN 0 m0]),(4728,[tP 1 (m2 0 1 2 1)])],
  .comb 4778 [(3917,[tN 0 m0]),(4728,[tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 4779 [(3885,[tN 0 m0]),(4728,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4780 [(4036,[tN 0 m0]),(4728,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4781 [(3527,[tN 0 m0]),(4728,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4782 [(4564,[tN 0 m0]),(4728,[tN 0 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 4783 [(4576,[tN 0 m0]),(4728,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4784 [(4577,[tN 0 m0]),(4728,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4785 [(4299,[tN 0 m0]),(4728,[tP 1 (m1 2 1)])],
  .comb 4786 [(4618,[tN 0 m0]),(4728,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 4787 [(4145,[tN 0 m0]),(4728,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4788 [(4146,[tN 0 m0]),(4728,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4789 [(3887,[tN 0 m0]),(4728,[tP 1 (m1 1 1)])],
  .comb 4790 [(4147,[tN 0 m0]),(4728,[tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 4791 [(3888,[tN 0 m0]),(4728,[tP 1 (m1 1 2)])],
  .comb 4792 [(4180,[tN 0 m0]),(4728,[tP 1 (m2 1 1 3 1)])],
  .comb 4793 [(4712,[tN 0 m0]),(4728,[tP 1 (m2 2 1 3 2)])],
  .comb 4794 [(4305,[tN 0 m0]),(4728,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 4795 [(4555,[tN 0 m0]),(4728,[tP 1 (m2 1 1 2 2)])],
  .comb 4796 [(4678,[tN 0 m0]),(4728,[tP 1 (m2 0 1 1 2)])],
  .comb 4797 [(4713,[tN 0 m0]),(4728,[tP 1 (m2 2 1 3 2)])],
  .comb 4798 [(4691,[tN 0 m0]),(4728,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 4799 [(4534,[tN 0 m0]),(4728,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4800 [(3877,[tN 0 m0]),(4728,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 4801 [(4592,[tN 0 m0]),(4728,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 4802 [(4504,[tP 1 m0]),(2920,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 4803 [(4488,[tP 1 m0]),(2920,[tP 1 (m1 0 1)])],
  .comb 4804 [(2993,[tP 1 m0]),(2920,[tP 1 (m2 2 1 3 1)])],
  .comb 4805 [(3175,[tP 1 m0]),(2920,[tP 1 (m2 0 1 1 1)])],
  .comb 4806 [(4584,[tP 1 m0]),(2920,[tP 2 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 4807 [(4104,[tP 1 m0]),(2920,[tP 1 (m1 3 1)])],
  .comb 4808 [(4041,[tP 1 m0]),(2920,[tN 0 (m1 2 1)])],
  .comb 4809 [(3553,[tP 1 m0]),(2920,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4810 [(4596,[tP 1 m0]),(2920,[tP 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 4811 [(2865,[tP 1 m0]),(3321,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4812 [(4636,[tP 1 m0]),(3321,[tN 0 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])],
  .comb 4813 [(2489,[tP 1 m0]),(3321,[tP 1 (m1 0 1)])],
  .comb 4814 [(4506,[tP 1 m0]),(3321,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 4815 [(3570,[tP 1 m0]),(3321,[tP 1 (m2 0 1 2 1)])],
  .comb 4816 [(3571,[tP 1 m0]),(3321,[tN 0 (m2 0 1 2 1)])],
  .comb 4817 [(4487,[tP 1 m0]),(3321,[tP 1 (m1 3 1)])],
  .comb 4818 [(3572,[tP 1 m0]),(3321,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 4819 [(3573,[tP 1 m0]),(3321,[tN 0 (m2 0 1 1 1)])],
  .comb 4820 [(3574,[tP 1 m0]),(3321,[tP 1 (m2 0 1 2 1),tN 0 (m2 1 1 2 1)])],
  .comb 4821 [(4560,[tP 1 m0]),(3321,[tP 1 (m2 2 1 3 1)])],
  .comb 4822 [(3577,[tP 1 m0]),(3321,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 4823 [(3341,[tP 1 m0]),(3321,[tN 0 (m1 0 1)])],
  .comb 4824 [(3342,[tP 1 m0]),(3321,[tP 1 (m1 0 1)])],
  .comb 4825 [(4519,[tP 1 m0]),(3321,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4826 [(3579,[tP 1 m0]),(3321,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 4827 [(3580,[tP 1 m0]),(3321,[tN 0 (m2 0 1 2 1)])],
  .comb 4828 [(2484,[tP 1 m0]),(3321,[tN 0 (m1 2 1)])],
  .comb 4829 [(3581,[tP 1 m0]),(3321,[tP 1 (m2 0 1 2 1)])],
  .comb 4830 [(2809,[tP 1 m0]),(3321,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 4831 [(4643,[tP 1 m0]),(3321,[tN 0 (m1 2 1)])],
  .comb 4832 [(3584,[tP 1 m0]),(3321,[tN 0 (m2 0 1 1 1)])],
  .comb 4833 [(4536,[tP 1 m0]),(3321,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4834 [(3992,[tP 1 m0]),(3321,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 4835 [(3586,[tP 1 m0]),(3321,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4836 [(4436,[tN 0 m0]),(4826,[tP 1 (m1 2 1)])],
  .comb 4837 [(3829,[tN 0 m0]),(4826,[tP 1 (m1 2 1)])],
  .comb 4838 [(4830,[tN 0 m0]),(4826,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 4839 [(4647,[tN 0 m0]),(4826,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4840 [(4769,[tN 0 m0]),(4826,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4841 [(4818,[tN 0 m0]),(4826,[tP 1 (m1 1 1)])],
  .divGuard 4842 4841 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 4843 [(3371,[tN 0 m0]),(4826,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4844 [(4653,[tN 0 m0]),(4826,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4845 [(4656,[tN 0 m0]),(4826,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 4846 [(4657,[tN 0 m0]),(4826,[tP 2 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 4847 [(3578,[tN 0 m0]),(4826,[tP 1 m0])],
  .divGuard 4848 4847 0,
  .divGuard 4849 4848 1,
  .comb 4850 [(4658,[tN 0 m0]),(4826,[tP 2 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 4851 [(4659,[tN 0 m0]),(4826,[tP 2 (m3 0 1 1 2 2 1)])],
  .comb 4852 [(4572,[tN 0 m0]),(4826,[tN 1 (m3 0 2 1 1 2 1)])],
  .comb 4853 [(4662,[tN 0 m0]),(4826,[tN 0 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])],
  .divGuard 4854 4853 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 4855 [(4664,[tN 0 m0]),(4826,[tP 2 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4856 [(4665,[tN 0 m0]),(4826,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4857 [(4666,[tN 0 m0]),(4826,[tP 2 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4858 [(4667,[tN 0 m0]),(4826,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 4859 [(4773,[tN 0 m0]),(4826,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4860 [(4626,[tN 0 m0]),(4826,[tN 0 (m2 1 1 2 1)])],
  .comb 4861 [(4470,[tN 0 m0]),(4826,[tP 1 (m2 0 1 2 1)])],
  .comb 4862 [(4674,[tN 0 m0]),(4826,[tN 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 4863 [(4675,[tN 0 m0]),(4826,[tN 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4864 [(4676,[tN 0 m0]),(4826,[tP 2 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4865 [(4632,[tN 0 m0]),(4826,[tN 1 (m2 0 2 2 1)])],
  .comb 4866 [(4679,[tN 0 m0]),(4826,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .divGuard 4867 4866 1,
  .comb 4868 [(4682,[tN 0 m0]),(4826,[tN 0 (m2 1 1 3 1)])],
  .comb 4869 [(4683,[tN 0 m0]),(4826,[tN 0 (m2 0 1 3 1)])],
  .comb 4870 [(4684,[tN 0 m0]),(4826,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 4871 [(3769,[tN 0 m0]),(4826,[tN 0 (m2 0 1 2 1)])],
  .comb 4872 [(4685,[tN 0 m0]),(4826,[tN 0 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 4873 [(4114,[tP 1 m0]),(4140,[tN 0 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 4874 [(4115,[tP 1 m0]),(4140,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 4875 [(3813,[tP 1 m0]),(4140,[tP 1 (m1 0 1)])],
  .comb 4876 [(4776,[tP 1 m0]),(4140,[tP 1 (m1 0 1)])],
  .comb 4877 [(2588,[tP 1 m0]),(4140,[tN 0 (m1 1 1)])],
  .comb 4878 [(4122,[tP 1 m0]),(4140,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 4879 [(4501,[tP 1 m0]),(4140,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4880 [(4772,[tP 1 m0]),(4140,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4881 [(2953,[tP 1 m0]),(4140,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4882 [(4127,[tP 1 m0]),(4140,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 4883 [(3560,[tP 1 m0]),(4140,[tP 1 m0])],
  .divGuard 4884 4883 1,
  .comb 4885 [(3561,[tP 1 m0]),(4140,[tP 1 m0])],
  .divGuard 4886 4885 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 4887 [(4128,[tP 1 m0]),(4140,[tP 2 (m3 1 1 2 2 3 1)])],
  .comb 4888 [(4129,[tP 1 m0]),(4140,[tN 1 (m3 1 2 2 1 3 1)])],
  .comb 4889 [(4782,[tP 1 m0]),(4140,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4890 [(4783,[tP 1 m0]),(4140,[tP 2 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 4891 [(4784,[tP 1 m0]),(4140,[tN 1 (m3 0 1 1 2 2 1)])],
  .comb 4892 [(4801,[tP 1 m0]),(4140,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4893 [(4768,[tP 1 m0]),(4140,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4894 [(4770,[tP 1 m0]),(4140,[tN 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 4895 [(4771,[tP 1 m0]),(4140,[tP 2 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4896 [(4034,[tP 1 m0]),(4140,[tP 1 (m2 1 1 2 1)])],
  .comb 4897 [(4141,[tP 1 m0]),(4140,[tN 0 (m2 1 1 2 1)])],
  .comb 4898 [(4777,[tP 1 m0]),(4140,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 4899 [(4401,[tP 1 m0]),(4140,[tP 1 (m2 0 1 1 1)])],
  .comb 4900 [(4787,[tP 1 m0]),(4140,[tP 2 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4901 [(4788,[tP 1 m0]),(4140,[tP 2 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4902 [(4790,[tP 1 m0]),(4140,[tN 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 4903 [(4795,[tP 1 m0]),(4140,[tN 1 (m2 0 1 2 2)])],
  .comb 4904 [(4796,[tP 1 m0]),(4140,[tN 1 (m2 0 1 1 2)])],
  .comb 4905 [(4150,[tP 1 m0]),(4140,[tN 0 (m1 3 1)])],
  .comb 4906 [(4151,[tP 1 m0]),(4140,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 4907 [(4152,[tP 1 m0]),(4140,[tN 0 (m2 1 1 2 1)])],
  .comb 4908 [(4154,[tP 1 m0]),(4140,[tN 0 (m1 2 1)])],
  .divGuard 4909 4908 1,
  .comb 4910 [(4873,[tP 1 m0]),(4909,[tN 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 4911 [(4774,[tP 1 m0]),(4909,[tN 0 (m1 0 1)])],
  .comb 4912 [(4117,[tP 1 m0]),(4909,[tN 0 (m1 1 1)])],
  .comb 4913 [(3812,[tP 1 m0]),(4909,[tN 0 (m1 0 1)])],
  .comb 4914 [(4804,[tP 1 m0]),(4909,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 4915 [(4807,[tP 1 m0]),(4909,[tN 0 (m1 3 2)])],
  .comb 4916 [(4808,[tP 1 m0]),(4909,[tP 1 (m2 2 1 3 1)])],
  .comb 4917 [(4878,[tP 1 m0]),(4909,[tP 1 (m2 1 1 2 2),tN 1 (m3 1 1 2 1 3 1)])],
  .comb 4918 [(4766,[tP 1 m0]),(4909,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 4919 [(4059,[tP 1 m0]),(4909,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4920 [(4091,[tP 1 m0]),(4909,[tP 1 (m2 0 1 3 1)])],
  .comb 4921 [(4030,[tP 1 m0]),(4909,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4922 [(4880,[tP 1 m0]),(4909,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 4923 [(4729,[tP 1 m0]),(4909,[tN 0 (m2 0 1 2 1)])],
  .comb 4924 [(4881,[tP 1 m0]),(4909,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4925 [(4882,[tP 1 m0]),(4909,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4926 [(4888,[tP 1 m0]),(4909,[tN 0 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 4927 [(4778,[tP 1 m0]),(4909,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 4928 [(4779,[tP 1 m0]),(4909,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 4929 [(4780,[tP 1 m0]),(4909,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4930 [(4131,[tP 1 m0]),(4909,[tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 4931 [(4890,[tP 1 m0]),(4909,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4932 [(4800,[tP 1 m0]),(4909,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 4933 [(4135,[tP 1 m0]),(4909,[tP 1 (m1 2 1),tN 0 (m1 3 1)])],
  .comb 4934 [(4893,[tP 1 m0]),(4909,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 4935 [(4895,[tP 1 m0]),(4909,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4936 [(4139,[tP 1 m0]),(4909,[tN 0 (m2 1 1 3 1)])],
  .comb 4937 [(4896,[tP 1 m0]),(4909,[tN 0 (m2 1 1 2 1)])],
  .comb 4938 [(4546,[tP 1 m0]),(4909,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 4939 [(4775,[tP 1 m0]),(4909,[tN 0 (m2 0 1 3 1)])],
  .comb 4940 [(4628,[tP 1 m0]),(4909,[tN 0 (m2 0 1 3 1)])],
  .comb 4941 [(4758,[tP 1 m0]),(4909,[tN 0 (m2 0 1 2 1)])],
  .comb 4942 [(4900,[tP 1 m0]),(4909,[tP 2 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 4943 [(4901,[tP 1 m0]),(4909,[tP 2 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4944 [(4902,[tP 1 m0]),(4909,[tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4945 [(4793,[tP 1 m0]),(4909,[tN 0 (m2 0 1 3 2)])],
  .comb 4946 [(4903,[tP 1 m0]),(4909,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 4947 [(4905,[tP 1 m0]),(4909,[tN 0 (m1 2 1)])],
  .comb 4948 [(4906,[tP 1 m0]),(4909,[tP 1 (m2 2 1 3 1)])],
  .comb 4949 [(4907,[tP 1 m0]),(4909,[tN 0 (m2 1 1 2 1)])],
  .comb 4950 [(3686,[tN 0 m0]),(4948,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 4951 [(4914,[tN 0 m0]),(4948,[tP 1 (m1 3 1)])],
  .comb 4952 [(3700,[tN 0 m0]),(4948,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4953 [(4809,[tN 0 m0]),(4948,[tN 0 (m1 3 1)])],
  .comb 4954 [(4942,[tN 0 m0]),(4948,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 4955 [(4925,[tN 0 m0]),(4948,[tP 1 (m2 1 1 3 1)])],
  .comb 4956 [(4699,[tN 0 m0]),(4948,[tP 1 (m2 0 1 3 1)])],
  .comb 4957 [(4887,[tN 0 m0]),(4948,[tP 1 (m2 1 1 2 1)])],
  .comb 4958 [(4701,[tN 0 m0]),(4948,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 4959 [(4731,[tN 0 m0]),(4948,[tP 1 (m1 0 1)])],
  .comb 4960 [(4516,[tN 0 m0]),(4948,[tP 1 (m2 0 1 1 1)])],
  .comb 4961 [(3685,[tP 1 m0]),(4673,[tP 1 (m1 3 1)])],
  .comb 4962 [(3827,[tP 1 m0]),(4673,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 4963 [(4639,[tP 1 m0]),(4673,[tP 1 (m1 0 1)])],
  .comb 4964 [(3430,[tP 1 m0]),(4673,[tP 1 (m2 0 1 3 1)])],
  .comb 4965 [(3994,[tP 1 m0]),(4673,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4966 [(4834,[tP 1 m0]),(4673,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 4967 [(4612,[tP 1 m0]),(4673,[tP 1 (m2 2 2 3 1)])],
  .comb 4968 [(4839,[tP 1 m0]),(4673,[tP 1 (m2 0 1 1 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4969 [(4507,[tP 1 m0]),(4673,[tN 0 (m2 1 1 2 2)])],
  .comb 4970 [(3626,[tP 1 m0]),(4673,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .divGuard 4971 4970 0,
  .comb 4972 [(4509,[tP 1 m0]),(4673,[tN 0 (m1 2 2)])],
  .comb 4973 [(4843,[tP 1 m0]),(4673,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4974 [(3628,[tP 1 m0]),(4673,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .divGuard 4975 4974 0,
  .comb 4976 [(4845,[tP 1 m0]),(4673,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4977 [(4846,[tP 1 m0]),(4673,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 4978 [(4850,[tP 1 m0]),(4673,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 4979 [(4852,[tP 1 m0]),(4673,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4980 [(4663,[tP 1 m0]),(4673,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 4981 [(3993,[tP 1 m0]),(4673,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4982 [(4855,[tP 1 m0]),(4673,[tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 4983 [(4857,[tP 1 m0]),(4673,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4984 [(4858,[tP 1 m0]),(4673,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4985 [(4859,[tP 1 m0]),(4673,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4986 [(4627,[tP 1 m0]),(4673,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 4987 [(4940,[tP 1 m0]),(4673,[tP 1 (m2 0 1 3 1)])],
  .comb 4988 [(4757,[tP 1 m0]),(4673,[tN 0 (m1 2 2)])],
  .comb 4989 [(4862,[tP 1 m0]),(4673,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4990 [(4863,[tP 1 m0]),(4673,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 4991 [(4864,[tP 1 m0]),(4673,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4992 [(4865,[tP 1 m0]),(4673,[tN 0 (m2 0 1 2 2)])],
  .comb 4993 [(3549,[tP 1 m0]),(4673,[tN 0 (m3 0 1 2 1 3 1),tN 0 (m2 0 1 3 2)])],
  .comb 4994 [(4867,[tP 1 m0]),(4673,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .divGuard 4995 4994 2,
  .comb 4996 [(4868,[tP 1 m0]),(4673,[tP 1 (m2 1 1 2 1)])],
  .comb 4997 [(4869,[tP 1 m0]),(4673,[tP 1 (m2 0 1 2 1)])],
  .comb 4998 [(4870,[tP 1 m0]),(4673,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 4999 [(4872,[tP 1 m0]),(4673,[tP 1 (m2 0 1 2 1),tN 0 (m2 1 1 2 1)])],
  .divGuard 5000 4999 0,
  .comb 5001 [(4702,[tN 0 m0]),(3551,[tN 0 (m1 1 1)])],
  .comb 5002 [(3784,[tN 0 m0]),(3551,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 5003 [(4606,[tN 0 m0]),(3551,[tN 0 (m1 0 1)])],
  .comb 5004 [(4719,[tN 0 m0]),(3551,[tN 0 (m2 0 1 3 1)])],
  .comb 5005 [(3194,[tN 0 m0]),(3551,[tN 0 (m1 3 1)])],
  .comb 5006 [(4052,[tN 0 m0]),(3551,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 5007 [(4096,[tN 0 m0]),(3551,[tP 1 (m1 3 2)])],
  .comb 5008 [(4735,[tN 0 m0]),(3551,[tP 1 (m2 2 1 3 1)])],
  .comb 5009 [(4741,[tN 0 m0]),(3551,[tP 1 (m2 0 1 1 2),tN 1 (m3 0 1 2 1 3 1)])],
  .comb 5010 [(4967,[tN 0 m0]),(3551,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 5011 [(4742,[tN 0 m0]),(3551,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5012 [(4157,[tN 0 m0]),(3551,[tN 0 (m2 1 1 3 1)])],
  .comb 5013 [(4046,[tN 0 m0]),(3551,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5014 [(4452,[tN 0 m0]),(3551,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 5015 [(4956,[tN 0 m0]),(3551,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 5016 [(4958,[tN 0 m0]),(3551,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 5017 [(4744,[tN 0 m0]),(3551,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5018 [(3550,[tN 0 m0]),(3551,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .divGuard 5019 5018 2,
  .divGuard 5020 5019 3,
  .comb 5021 [(4747,[tN 0 m0]),(3551,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 5022 [(4748,[tN 0 m0]),(3551,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 5023 [(4749,[tN 0 m0]),(3551,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 5024 [(4619,[tN 0 m0]),(3551,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 5025 [(4751,[tN 0 m0]),(3551,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 5026 [(4753,[tN 0 m0]),(3551,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 5027 [(4754,[tN 0 m0]),(3551,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5028 [(4756,[tN 0 m0]),(3551,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5029 [(4938,[tN 0 m0]),(3551,[tN 0 (m2 1 1 3 1)])],
  .comb 5030 [(4939,[tN 0 m0]),(3551,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 5031 [(4899,[tN 0 m0]),(3551,[tN 0 (m2 1 1 2 1)])],
  .comb 5032 [(4672,[tN 0 m0]),(3551,[tP 1 (m2 1 1 3 1)])],
  .comb 5033 [(4759,[tN 0 m0]),(3551,[tN 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5034 [(4760,[tN 0 m0]),(3551,[tN 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 5035 [(4761,[tN 0 m0]),(3551,[tN 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5036 [(4945,[tN 0 m0]),(3551,[tN 0 (m2 1 1 3 2)])],
  .comb 5037 [(4946,[tN 0 m0]),(3551,[tP 1 (m2 1 1 2 2)])],
  .comb 5038 [(4797,[tN 0 m0]),(3551,[tN 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 5039 [(4762,[tN 0 m0]),(3551,[tP 1 (m2 1 2 3 1)])],
  .comb 5040 [(4763,[tN 0 m0]),(3551,[tN 0 (m2 0 1 3 1)])],
  .comb 5041 [(4764,[tN 0 m0]),(3551,[tP 1 (m2 0 1 2 1)])],
  .comb 5042 [(4163,[tP 1 m0]),(4886,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk10 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step10_ok : checkStepChunk bank (deg3Guards 1) stepChunk10 = true := by
  unfold stepChunk10 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
