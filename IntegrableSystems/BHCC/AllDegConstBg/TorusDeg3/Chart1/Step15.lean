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
  .comb 6604 [(5697,[tN 0 m0]),(5900,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6605 [(5684,[tN 0 m0]),(5900,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6606 [(6582,[tN 0 m0]),(5900,[tP 1 (m2 0 1 2 1)])],
  .comb 6607 [(6552,[tN 0 m0]),(5900,[tN 0 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 6608 [(6553,[tN 0 m0]),(5900,[tN 0 (m2 0 1 1 2)])],
  .comb 6609 [(6555,[tN 0 m0]),(5900,[tN 0 (m2 0 1 3 2)])],
  .comb 6610 [(6556,[tN 0 m0]),(5900,[tN 0 (m2 1 1 2 2)])],
  .comb 6611 [(6500,[tN 0 m0]),(5900,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 6612 [(6228,[tN 0 m0]),(5900,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 6613 [(6113,[tN 0 m0]),(6187,[tP 1 (m2 1 1 3 1)])],
  .comb 6614 [(6472,[tN 0 m0]),(6187,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6615 [(6473,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 6616 [(6377,[tN 0 m0]),(6187,[tN 0 (m2 0 1 3 1)])],
  .comb 6617 [(6119,[tN 0 m0]),(6187,[tP 1 (m2 0 1 2 1)])],
  .comb 6618 [(6326,[tN 0 m0]),(6187,[tP 1 (m1 0 2)])],
  .comb 6619 [(6479,[tN 0 m0]),(6187,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 6620 [(6481,[tN 0 m0]),(6187,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6621 [(6483,[tN 0 m0]),(6187,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6622 [(6484,[tN 0 m0]),(6187,[tN 0 (m2 1 2 2 2)])],
  .comb 6623 [(6485,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 6624 [(6482,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 6625 [(6373,[tN 0 m0]),(6187,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6626 [(6589,[tN 0 m0]),(6187,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6627 [(6489,[tN 0 m0]),(6187,[tN 0 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 6628 [(6490,[tN 0 m0]),(6187,[tP 1 (m2 1 2 2 1)])],
  .comb 6629 [(6601,[tN 0 m0]),(6187,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6630 [(6379,[tN 0 m0]),(6187,[tP 1 (m2 1 2 3 1)])],
  .comb 6631 [(6300,[tN 0 m0]),(6187,[tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 6632 [(6493,[tN 0 m0]),(6187,[tP 1 (m2 0 1 1 2)])],
  .comb 6633 [(6494,[tN 0 m0]),(6187,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 6634 [(6495,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 6635 [(6496,[tN 0 m0]),(6187,[tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 6636 [(6498,[tN 0 m0]),(6187,[tN 0 (m2 1 2 3 1)])],
  .comb 6637 [(6139,[tN 0 m0]),(6187,[tP 1 (m2 1 2 3 1)])],
  .comb 6638 [(6140,[tN 0 m0]),(6187,[tN 0 (m2 0 2 3 1)])],
  .comb 6639 [(6388,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 6640 [(6574,[tN 0 m0]),(6187,[tN 0 (m1 0 1)])],
  .comb 6641 [(6511,[tN 0 m0]),(6187,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6642 [(6510,[tN 0 m0]),(6187,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6643 [(6509,[tN 0 m0]),(6187,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 6644 [(6508,[tN 0 m0]),(6187,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 6645 [(6515,[tN 0 m0]),(6187,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6646 [(6516,[tN 0 m0]),(6187,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6647 [(6370,[tN 0 m0]),(6187,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 6648 [(6518,[tN 0 m0]),(6187,[tN 0 (m2 1 1 2 1)])],
  .comb 6649 [(6519,[tN 0 m0]),(6187,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6650 [(6520,[tN 0 m0]),(6187,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6651 [(6521,[tN 0 m0]),(6187,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 6652 [(6522,[tN 0 m0]),(6187,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6653 [(6360,[tN 0 m0]),(6187,[tP 1 (m2 1 1 3 1)])],
  .comb 6654 [(6564,[tN 0 m0]),(6187,[tN 0 (m2 0 1 3 1)])],
  .comb 6655 [(6376,[tN 0 m0]),(6187,[tN 0 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 6656 [(6321,[tN 0 m0]),(6187,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6657 [(6292,[tN 0 m0]),(6187,[tN 0 (m2 1 1 2 2)])],
  .comb 6658 [(6577,[tN 0 m0]),(6187,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6659 [(6533,[tN 0 m0]),(6187,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 6660 [(6536,[tN 0 m0]),(6187,[tN 0 (m2 0 1 1 1)])],
  .comb 6661 [(6535,[tN 0 m0]),(6187,[tP 1 (m2 0 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 6662 [(6539,[tN 0 m0]),(6187,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6663 [(6506,[tN 0 m0]),(6187,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 6664 [(6538,[tN 0 m0]),(6187,[tN 0 (m2 0 1 1 1)])],
  .comb 6665 [(6544,[tN 0 m0]),(6187,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6666 [(6547,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6667 [(6549,[tN 0 m0]),(6187,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 6668 [(6383,[tN 0 m0]),(6187,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6669 [(6330,[tN 0 m0]),(6187,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 6670 [(6386,[tN 0 m0]),(6187,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 6671 [(6559,[tN 0 m0]),(6187,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 6672 [(6590,[tP 1 m0]),(5859,[tP 1 m0])],
  .comb 6673 [(6655,[tN 0 m0]),(5857,[tP 1 m0])],
  .comb 6674 [(6528,[tN 0 m0]),(5759,[tP 1 m0])],
  .comb 6675 [(6610,[tN 0 m0]),(5645,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 6676 [(6669,[tN 0 m0]),(5649,[tN 0 (m2 0 1 3 1)])],
  .comb 6677 [(6657,[tN 0 m0]),(5856,[tP 1 m0])],
  .comb 6678 [(6530,[tP 1 m0]),(5923,[tP 1 m0])],
  .comb 6679 [(6675,[tP 1 m0]),(5924,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 6680 [(6609,[tP 1 m0]),(5942,[tN 0 (m2 0 1 3 1)])],
  .comb 6681 [(6557,[tN 0 m0]),(5937,[tP 1 (m2 0 1 1 1)])],
  .comb 6682 [(6649,[tN 0 m0]),(6502,[tN 0 (m2 0 1 2 1)])],
  .comb 6683 [(6532,[tN 0 m0]),(6502,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 6684 [(6599,[tN 0 m0]),(6502,[tN 0 (m1 1 1)])],
  .comb 6685 [(6512,[tN 0 m0]),(6502,[tP 1 (m2 0 1 1 1)])],
  .comb 6686 [(6540,[tN 0 m0]),(6502,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6687 [(6603,[tN 0 m0]),(6502,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 6688 [(6541,[tN 0 m0]),(6502,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6689 [(6604,[tN 0 m0]),(6502,[tN 0 (m2 1 1 3 1)])],
  .comb 6690 [(6542,[tN 0 m0]),(6502,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6691 [(6605,[tN 0 m0]),(6502,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 6692 [(6650,[tP 1 m0]),(6503,[tN 0 (m2 1 1 3 1)])],
  .comb 6693 [(6659,[tP 1 m0]),(6503,[tN 0 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 6694 [(6534,[tP 1 m0]),(6503,[tP 1 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 6695 [(6661,[tP 1 m0]),(6503,[tN 0 (m1 0 1),tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 6696 [(6513,[tP 1 m0]),(6503,[tN 0 (m2 1 1 2 1)])],
  .comb 6697 [(6514,[tP 1 m0]),(6503,[tN 0 (m2 0 1 1 1)])],
  .comb 6698 [(6665,[tP 1 m0]),(6503,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6699 [(6619,[tP 1 m0]),(6503,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 6700 [(6381,[tP 1 m0]),(6503,[tN 0 (m2 2 1 3 1)])],
  .comb 6701 [(6667,[tP 1 m0]),(6503,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6702 [(6567,[tP 1 m0]),(6503,[tN 0 (m2 0 1 3 1)])],
  .comb 6703 [(6668,[tP 1 m0]),(6503,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 6704 [(6468,[tP 1 m0]),(6318,[tN 0 (m1 3 1)])],
  .comb 6705 [(6471,[tP 1 m0]),(6318,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6706 [(6699,[tP 1 m0]),(6318,[tP 1 (m2 0 1 3 1)])],
  .comb 6707 [(6620,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 6708 [(6621,[tP 1 m0]),(6318,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6709 [(6624,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 6710 [(6622,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 6711 [(6623,[tP 1 m0]),(6318,[tP 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 6712 [(6220,[tP 1 m0]),(6318,[tP 1 (m2 2 2 3 1)])],
  .comb 6713 [(6221,[tP 1 m0]),(6318,[tP 1 (m2 0 1 2 2)])],
  .comb 6714 [(6593,[tP 1 m0]),(6318,[tP 1 (m2 1 1 3 2)])],
  .comb 6715 [(6595,[tP 1 m0]),(6318,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 6716 [(6596,[tP 1 m0]),(6318,[tN 0 (m2 1 1 2 2)])],
  .comb 6717 [(6597,[tP 1 m0]),(6318,[tN 0 (m2 1 1 2 2)])],
  .comb 6718 [(6223,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6719 [(6634,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 6720 [(6635,[tP 1 m0]),(6318,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 6721 [(6633,[tP 1 m0]),(6318,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 6722 [(6612,[tP 1 m0]),(6318,[tP 1 (m2 0 1 2 2)])],
  .comb 6723 [(6229,[tP 1 m0]),(6318,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 6724 [(6387,[tP 1 m0]),(6318,[tN 0 (m2 0 1 3 2)])],
  .comb 6725 [(6334,[tP 1 m0]),(6318,[tP 1 (m2 0 1 2 2)])],
  .comb 6726 [(6346,[tP 1 m0]),(6318,[tN 0 (m1 3 1)])],
  .comb 6727 [(6572,[tP 1 m0]),(6318,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 6728 [(6642,[tP 1 m0]),(6318,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6729 [(6641,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 6730 [(6643,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6731 [(6644,[tP 1 m0]),(6318,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 6732 [(6682,[tP 1 m0]),(6318,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6733 [(6692,[tP 1 m0]),(6318,[tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6734 [(6651,[tP 1 m0]),(6318,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6735 [(6656,[tP 1 m0]),(6318,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 6736 [(6673,[tP 1 m0]),(6318,[tN 0 (m2 0 1 3 2)])],
  .comb 6737 [(6677,[tP 1 m0]),(6318,[tN 0 (m2 0 1 2 2)])],
  .comb 6738 [(6658,[tP 1 m0]),(6318,[tN 0 (m2 0 2 2 1)])],
  .comb 6739 [(6683,[tP 1 m0]),(6318,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 6740 [(6693,[tP 1 m0]),(6318,[tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 0 1 3 2)])],
  .comb 6741 [(6695,[tP 1 m0]),(6318,[tP 1 (m2 0 1 3 1)])],
  .comb 6742 [(6663,[tP 1 m0]),(6318,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 6743 [(6684,[tP 1 m0]),(6318,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 6744 [(6698,[tP 1 m0]),(6318,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 6745 [(6701,[tP 1 m0]),(6318,[tN 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 6746 [(6676,[tP 1 m0]),(6318,[tP 1 (m2 0 2 2 2)])],
  .comb 6747 [(6670,[tP 1 m0]),(6318,[tP 1 (m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 6748 [(6735,[tN 0 m0]),(5854,[tN 0 m0])],
  .comb 6749 [(6525,[tN 0 m0]),(5855,[tN 0 m0])],
  .comb 6750 [(6591,[tP 1 m0]),(5878,[tP 1 m0])],
  .comb 6751 [(6746,[tN 0 m0]),(5870,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 6752 [(6747,[tN 0 m0]),(5877,[tP 1 (m2 0 1 3 1)])],
  .comb 6753 [(6680,[tN 0 m0]),(6006,[tN 0 (m2 1 1 3 1)])],
  .comb 6754 [(6563,[tN 0 m0]),(6504,[tP 1 (m2 0 1 3 1)])],
  .comb 6755 [(6734,[tN 0 m0]),(6504,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 6756 [(6645,[tN 0 m0]),(6504,[tP 1 (m2 2 1 3 1)])],
  .comb 6757 [(6517,[tN 0 m0]),(6504,[tN 0 (m2 1 1 2 1)])],
  .comb 6758 [(6745,[tN 0 m0]),(6504,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6759 [(6545,[tN 0 m0]),(6504,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 6760 [(6652,[tN 0 m0]),(6505,[tN 0 (m2 1 1 3 1)])],
  .comb 6761 [(6660,[tN 0 m0]),(6505,[tN 0 (m1 1 1)])],
  .comb 6762 [(6666,[tN 0 m0]),(6505,[tN 0 (m2 0 1 2 1)])],
  .comb 6763 [(6664,[tN 0 m0]),(6505,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 6764 [(6548,[tN 0 m0]),(6505,[tP 1 (m2 0 1 1 1)])],
  .comb 6765 [(6646,[tN 0 m0]),(6505,[tN 0 (m2 2 1 3 1)])],
  .comb 6766 [(6546,[tN 0 m0]),(6505,[tN 0 (m2 1 1 2 1)])],
  .comb 6767 [(6744,[tN 0 m0]),(6505,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 6768 [(6602,[tP 1 m0]),(6592,[tP 1 m0])],
  .divGuard 6769 6768 0,
  .divGuard 6770 6769 1,
  .divGuard 6771 6770 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .divGuard 6772 6771 4,
  .divGuard 6773 6772 5,
  .comb 6774 [(6598,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 2 3 3),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 6775 [(5316,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 1 2 3 3 1),tP 1 (m3 0 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 6776 [(6492,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 1 4 2 2 3 2),tP 1 (m3 1 2 2 2 3 2),tN 0 (m2 1 2 2 2)])],
  .comb 6777 [(5932,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 1),tN 0 (m3 1 4 2 1 3 2),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 1 3 2),tN 0 (m2 1 2 2 1),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 6778 [(5350,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 2 1 3 1),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6779 [(5739,[tN 0 m0]),(6773,[tN 0 (m2 1 2 3 2),tP 1 (m1 3 2),tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 6780 [(5740,[tN 0 m0]),(6773,[tP 1 (m2 0 1 1 2),tN 0 (m2 1 5 3 2),tP 1 (m2 1 3 3 2)])],
  .comb 6781 [(5943,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 3),tN 0 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 1),tP 1 (m3 0 1 2 1 3 1),tP 1 (m3 1 5 2 1 3 3),tN 0 (m3 1 3 2 1 3 3),tP 1 (m3 1 3 2 1 3 1)])],
  .comb 6782 [(5968,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2),tN 0 (m3 1 3 2 1 3 2),tP 1 (m2 1 3 3 3),tP 1 (m3 1 1 2 1 3 2),tN 0 (m2 1 1 2 1),tN 0 (m2 1 1 3 3),tP 1 (m2 1 1 3 1)])],
  .comb 6783 [(5293,[tN 0 m0]),(6773,[tN 0 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 6784 [(5295,[tN 0 m0]),(6773,[tN 0 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 6785 [(5970,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 1),tP 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 2 2 1),tP 1 (m3 1 5 2 1 3 2),tN 0 (m3 1 3 2 1 3 2),tP 1 (m2 1 3 2 1)])],
  .comb 6786 [(5587,[tN 0 m0]),(6773,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 6787 [(5972,[tN 0 m0]),(6773,[tN 0 (m3 0 1 1 4 3 2),tP 1 (m3 0 1 1 2 3 2),tN 0 (m2 0 1 1 2),tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 1 3 2 2 3 2),tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 6788 [(5974,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3),tP 1 (m3 0 1 2 2 3 2),tN 0 (m3 0 1 2 1 3 3),tN 0 (m3 1 3 2 1 3 3),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6789 [(5976,[tN 0 m0]),(6773,[tP 1 (m3 1 3 2 1 3 2),tP 1 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2),tP 1 (m2 1 1 2 1)])],
  .comb 6790 [(5391,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 1 2 3 3 1),tN 0 (m3 0 2 2 3 3 1),tN 0 (m3 0 1 1 1 3 2),tP 1 (m2 2 1 3 1)])],
  .comb 6791 [(5392,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 1 2 1 3 3),tP 1 (m3 0 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 6792 [(5798,[tN 0 m0]),(6773,[tN 0 (m3 0 2 1 2 3 3),tP 1 (m2 0 2 3 3),tP 1 (m3 0 1 1 1 3 1),tN 0 (m1 3 1)])],
  .comb 6793 [(5795,[tN 0 m0]),(6773,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 0 1 3 1),tP 1 (m2 1 5 3 3),tN 0 (m2 1 3 3 3)])],
  .comb 6794 [(5978,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 1 2 1 3 1),tP 1 (m3 0 2 1 2 3 2),tP 1 (m3 0 2 2 1 3 1),tN 0 (m2 0 2 3 2),tP 1 (m1 0 2),tN 0 (m3 0 1 1 3 3 2),tP 1 (m3 0 1 1 1 3 2),tN 0 (m2 0 1 1 1)])],
  .comb 6795 [(5980,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 6796 [(5987,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m4 0 2 1 4 2 2 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 5 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m3 0 1 1 2 3 1),tN 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 6 2 1 3 3),tP 1 (m3 1 4 2 1 3 3),tP 1 (m3 1 4 2 1 3 1),tN 1 (m3 1 3 2 2 3 1),tN 0 (m3 1 2 2 1 3 1),tP 2 (m3 1 1 2 2 3 1)])],
  .comb 6797 [(6704,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 1 1 1 2 3 3 2),tN 0 (m3 1 4 2 2 3 3),tN 0 (m2 1 3 3 2),tP 1 (m3 1 2 2 2 3 3),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 6798 [(6617,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6799 [(6340,[tN 0 m0]),(6773,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 6800 [(5917,[tN 0 m0]),(6773,[tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 2 1 3 2),tP 1 (m2 0 1 3 1),tN 0 (m2 1 3 3 3),tP 1 (m2 1 1 3 3),tN 0 (m2 1 1 3 1)])],
  .comb 6801 [(5238,[tN 0 m0]),(6773,[tN 0 (m2 1 2 3 1),tP 1 (m1 3 1)])],
  .comb 6802 [(5920,[tN 0 m0]),(6773,[tN 0 (m2 1 4 3 3),tP 1 (m2 1 4 3 1),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 3 3),tN 1 (m2 1 2 3 1)])],
  .comb 6803 [(5921,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 4 2 2 3 1),tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 6 2 1 3 2),tN 0 (m2 1 5 3 2),tN 0 (m3 1 4 2 1 3 2),tP 1 (m2 1 4 2 1),tP 1 (m2 1 3 3 2),tN 0 (m1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 6804 [(5922,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 6805 [(5927,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m2 1 4 3 3),tN 0 (m2 1 2 3 3),tP 1 (m2 1 2 3 1),tN 0 (m1 3 1)])],
  .comb 6806 [(5930,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 1 1 2 1),tP 1 (m3 1 4 2 1 3 2),tN 0 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 2 1)])],
  .comb 6807 [(5934,[tN 0 m0]),(6773,[tN 0 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2),tN 0 (m2 0 1 1 1),tP 1 (m2 1 2 3 2),tN 0 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 6808 [(5936,[tN 0 m0]),(6773,[tN 0 (m3 1 3 2 1 3 3),tN 0 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 6809 [(5938,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 3 1 1 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1),tP 1 (m3 0 2 2 1 3 1)])],
  .comb 6810 [(5352,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 1 2 1 3 1),tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 6811 [(5353,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 1 2 1 3 1),tP 1 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 6812 [(5743,[tN 0 m0]),(6773,[tN 0 (m2 1 2 3 3),tP 1 (m2 1 2 3 1),tP 1 (m1 3 3),tN 0 (m1 3 1)])],
  .comb 6813 [(5745,[tN 0 m0]),(6773,[tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 1 2 3 3),tN 0 (m1 3 3),tP 1 (m1 3 1)])],
  .comb 6814 [(5941,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 6815 [(5761,[tN 0 m0]),(6773,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m2 0 1 3 1),tN 0 (m2 1 5 3 1),tP 1 (m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 6816 [(5790,[tN 0 m0]),(6773,[tP 1 (m3 0 2 1 2 3 1),tN 0 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1),tP 1 (m1 3 1)])],
  .comb 6817 [(5945,[tN 0 m0]),(6773,[tP 1 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 2 3 3),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 3 2 2 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6818 [(5947,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2),tN 0 (m2 0 2 2 1),tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6819 [(5948,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 1),tP 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 6820 [(5950,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 1 2 2 3 2),tN 0 (m4 0 3 1 1 2 1 3 3),tN 0 (m3 0 2 2 2 3 2),tP 1 (m3 0 2 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6821 [(5952,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6822 [(5367,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 1 2 1 3 3),tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 2 1 3 3),tN 0 (m2 2 1 3 1)])],
  .comb 6823 [(5368,[tN 0 m0]),(6773,[tP 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 0 1 1 1 3 2),tN 0 (m2 2 3 3 1),tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 6824 [(5955,[tN 0 m0]),(6773,[tP 1 (m3 0 1 1 4 3 2),tN 0 (m3 0 1 1 2 3 2),tP 1 (m2 0 1 1 2),tP 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m2 1 3 3 2),tP 1 (m2 1 1 3 2)])],
  .comb 6825 [(5961,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 6826 [(5780,[tN 0 m0]),(6773,[tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 6827 [(5962,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 1),tP 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 6828 [(5969,[tN 0 m0]),(6773,[tN 0 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6829 [(5791,[tN 0 m0]),(6773,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 3 2 1 3 3),tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 6830 [(6587,[tN 0 m0]),(6773,[tP 1 (m4 0 3 1 2 2 3 3 2),tN 0 (m4 0 2 1 4 2 3 3 1),tN 0 (m4 0 2 1 1 2 3 3 2),tP 1 (m4 0 1 1 4 2 2 3 3),tP 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m3 1 6 2 2 3 2),tP 1 (m3 1 4 2 2 3 2),tN 0 (m2 1 4 2 2)])],
  .comb 6831 [(5971,[tN 0 m0]),(6773,[tP 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 4 2 1 3 3),tP 1 (m3 1 3 2 2 3 3),tP 1 (m3 1 3 2 1 3 4),tN 0 (m3 1 2 2 1 3 3),tP 1 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 3),tN 0 (m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 6832 [(5895,[tN 0 m0]),(6773,[tN 0 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

def stepChunk15 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57

theorem step15_ok : checkStepChunk bank (deg3Guards 1) stepChunk15 = true := by
  unfold stepChunk15 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
