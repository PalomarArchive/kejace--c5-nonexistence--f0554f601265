module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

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

def _p_Chart1_Step0_sub0 : List BankStep := [
  .divGuard 643 0 3,
  .divGuard 644 643 3,
  .divGuard 645 1 2,
  .divGuard 646 645 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub0 = true := by decide +kernel

def _p_Chart1_Step0_sub1 : List BankStep := [
  .divGuard 647 2 1,
  .divGuard 648 647 1,
  .divGuard 649 3 0,
  .divGuard 650 649 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub1 = true := by decide +kernel

def _p_Chart1_Step0_sub2 : List BankStep := [
  .divGuard 651 4 3,
  .divGuard 652 651 3,
  .divGuard 653 5 2,
  .divGuard 654 653 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub2 = true := by decide +kernel

def _p_Chart1_Step0_sub3 : List BankStep := [
  .divGuard 655 6 1,
  .divGuard 656 655 1,
  .divGuard 657 7 3,
  .divGuard 658 657 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub3 = true := by decide +kernel

def _p_Chart1_Step0_sub4 : List BankStep := [
  .divGuard 659 8 2,
  .divGuard 660 659 2,
  .divGuard 661 9 0,
  .divGuard 662 661 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub4 = true := by decide +kernel

def _p_Chart1_Step0_sub5 : List BankStep := [
  .divGuard 663 10 3,
  .divGuard 664 663 3,
  .divGuard 665 11 2,
  .divGuard 666 665 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub5 = true := by decide +kernel

def _p_Chart1_Step0_sub6 : List BankStep := [
  .divGuard 667 12 3,
  .divGuard 668 667 3,
  .divGuard 669 13 1,
  .divGuard 670 669 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub6 = true := by decide +kernel

def _p_Chart1_Step0_sub7 : List BankStep := [
  .divGuard 671 14 0,
  .divGuard 672 671 0,
  .divGuard 673 15 3,
  .divGuard 674 673 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub7 = true := by decide +kernel

def _p_Chart1_Step0_sub8 : List BankStep := [
  .divGuard 675 16 1,
  .divGuard 676 675 1,
  .divGuard 677 17 3,
  .divGuard 678 677 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub8 = true := by decide +kernel

def _p_Chart1_Step0_sub9 : List BankStep := [
  .divGuard 679 18 0,
  .divGuard 680 679 0,
  .divGuard 681 19 2,
  .divGuard 682 681 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub9 = true := by decide +kernel

def _p_Chart1_Step0_sub10 : List BankStep := [
  .divGuard 683 20 1,
  .divGuard 684 683 1,
  .divGuard 685 21 0,
  .divGuard 686 685 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub10 = true := by decide +kernel

def _p_Chart1_Step0_sub11 : List BankStep := [
  .divGuard 687 22 2,
  .divGuard 688 687 2,
  .divGuard 689 23 1,
  .divGuard 690 689 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub11 = true := by decide +kernel

def _p_Chart1_Step0_sub12 : List BankStep := [
  .divGuard 691 24 2,
  .divGuard 692 691 2,
  .divGuard 693 25 1,
  .divGuard 694 693 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub12 = true := by decide +kernel

def _p_Chart1_Step0_sub13 : List BankStep := [
  .divGuard 695 26 0,
  .divGuard 696 695 0,
  .divGuard 697 27 3,
  .divGuard 698 697 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub13 = true := by decide +kernel

def _p_Chart1_Step0_sub14 : List BankStep := [
  .divGuard 699 28 1,
  .divGuard 700 699 3,
  .divGuard 701 29 1,
  .divGuard 702 701 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub14 = true := by decide +kernel

def _p_Chart1_Step0_sub15 : List BankStep := [
  .divGuard 703 30 0,
  .divGuard 704 703 2,
  .divGuard 705 31 2,
  .divGuard 706 705 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub15 = true := by decide +kernel

def _p_Chart1_Step0_sub16 : List BankStep := [
  .divGuard 707 32 0,
  .divGuard 708 707 2,
  .divGuard 709 33 1,
  .divGuard 710 709 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub16 = true := by decide +kernel

def _p_Chart1_Step0_sub17 : List BankStep := [
  .divGuard 711 34 1,
  .divGuard 712 35 0,
  .divGuard 713 36 0,
  .divGuard 714 37 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub17 = true := by decide +kernel

def _p_Chart1_Step0_sub18 : List BankStep := [
  .divGuard 715 38 0,
  .divGuard 716 39 1,
  .divGuard 717 40 2,
  .divGuard 718 41 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub18 = true := by decide +kernel

def _p_Chart1_Step0_sub19 : List BankStep := [
  .divGuard 719 718 3,
  .divGuard 720 42 0,
  .divGuard 721 720 3,
  .divGuard 722 43 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub19 = true := by decide +kernel

def _p_Chart1_Step0_sub20 : List BankStep := [
  .divGuard 723 722 2,
  .divGuard 724 44 0,
  .divGuard 725 724 2,
  .divGuard 726 725 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub20 = true := by decide +kernel

def _p_Chart1_Step0_sub21 : List BankStep := [
  .divGuard 727 45 1,
  .divGuard 728 727 3,
  .divGuard 729 46 1,
  .divGuard 730 729 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub21 = true := by decide +kernel

def _p_Chart1_Step0_sub22 : List BankStep := [
  .divGuard 731 47 1,
  .divGuard 732 731 2,
  .divGuard 733 48 2,
  .divGuard 734 733 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub22 = true := by decide +kernel

def _p_Chart1_Step0_sub23 : List BankStep := [
  .divGuard 735 734 3,
  .divGuard 736 49 2,
  .divGuard 737 736 3,
  .divGuard 738 737 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub23 = true := by decide +kernel

def _p_Chart1_Step0_sub24 : List BankStep := [
  .divGuard 739 50 1,
  .divGuard 740 739 1,
  .divGuard 741 740 3,
  .divGuard 742 51 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub24 = true := by decide +kernel

def _p_Chart1_Step0_sub25 : List BankStep := [
  .divGuard 743 742 3,
  .divGuard 744 743 3,
  .divGuard 745 52 0,
  .divGuard 746 745 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub25 = true := by decide +kernel

def _p_Chart1_Step0_sub26 : List BankStep := [
  .divGuard 747 746 3,
  .divGuard 748 53 0,
  .divGuard 749 748 3,
  .divGuard 750 749 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub26 = true := by decide +kernel

def _p_Chart1_Step0_sub27 : List BankStep := [
  .divGuard 751 54 1,
  .divGuard 752 751 1,
  .divGuard 753 752 2,
  .divGuard 754 55 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub27 = true := by decide +kernel

def _p_Chart1_Step0_sub28 : List BankStep := [
  .divGuard 755 754 2,
  .divGuard 756 755 2,
  .divGuard 757 56 0,
  .divGuard 758 757 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub28 = true := by decide +kernel

def _p_Chart1_Step0_sub29 : List BankStep := [
  .divGuard 759 758 2,
  .divGuard 760 57 0,
  .divGuard 761 760 2,
  .divGuard 762 761 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub29 = true := by decide +kernel

def _p_Chart1_Step0_sub30 : List BankStep := [
  .divGuard 763 58 0,
  .divGuard 764 763 0,
  .divGuard 765 764 1,
  .divGuard 766 59 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub30 = true := by decide +kernel

def _p_Chart1_Step0_sub31 : List BankStep := [
  .divGuard 767 766 1,
  .divGuard 768 767 1,
  .divGuard 769 60 2,
  .divGuard 770 769 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub31 = true := by decide +kernel

def _p_Chart1_Step0_sub32 : List BankStep := [
  .divGuard 771 770 3,
  .divGuard 772 61 2,
  .divGuard 773 772 3,
  .divGuard 774 773 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub32 = true := by decide +kernel

def _p_Chart1_Step0_sub33 : List BankStep := [
  .divGuard 775 62 1,
  .divGuard 776 775 3,
  .divGuard 777 776 3,
  .divGuard 778 63 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub33 = true := by decide +kernel

def _p_Chart1_Step0_sub34 : List BankStep := [
  .divGuard 779 778 3,
  .divGuard 780 779 3,
  .divGuard 781 64 0,
  .divGuard 782 781 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub34 = true := by decide +kernel

def _p_Chart1_Step0_sub35 : List BankStep := [
  .divGuard 783 782 2,
  .divGuard 784 65 0,
  .divGuard 785 784 1,
  .divGuard 786 785 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub35 = true := by decide +kernel

def _p_Chart1_Step0_sub36 : List BankStep := [
  .divGuard 787 66 2,
  .divGuard 788 787 2,
  .divGuard 789 788 3,
  .divGuard 790 67 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub36 = true := by decide +kernel

def _p_Chart1_Step0_sub37 : List BankStep := [
  .divGuard 791 790 3,
  .divGuard 792 791 3,
  .divGuard 793 68 0,
  .divGuard 794 793 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub37 = true := by decide +kernel

def _p_Chart1_Step0_sub38 : List BankStep := [
  .divGuard 795 794 3,
  .divGuard 796 69 0,
  .divGuard 797 796 2,
  .divGuard 798 797 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub38 = true := by decide +kernel

def _p_Chart1_Step0_sub39 : List BankStep := [
  .divGuard 799 70 2,
  .divGuard 800 799 2,
  .divGuard 801 800 3,
  .divGuard 802 71 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub39 = true := by decide +kernel

def _p_Chart1_Step0_sub40 : List BankStep := [
  .divGuard 803 802 1,
  .divGuard 804 803 3,
  .divGuard 805 72 1,
  .divGuard 806 805 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub40 = true := by decide +kernel

def _p_Chart1_Step0_sub41 : List BankStep := [
  .divGuard 807 806 3,
  .divGuard 808 73 0,
  .divGuard 809 808 3,
  .divGuard 810 809 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub41 = true := by decide +kernel

def _p_Chart1_Step0_sub42 : List BankStep := [
  .divGuard 811 74 1,
  .divGuard 812 811 1,
  .divGuard 813 812 2,
  .divGuard 814 75 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub42 = true := by decide +kernel

def _p_Chart1_Step0_sub43 : List BankStep := [
  .divGuard 815 814 3,
  .divGuard 816 815 3,
  .divGuard 817 76 1,
  .divGuard 818 817 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub43 = true := by decide +kernel

def _p_Chart1_Step0_sub44 : List BankStep := [
  .divGuard 819 818 3,
  .divGuard 820 77 1,
  .divGuard 821 820 1,
  .divGuard 822 821 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub44 = true := by decide +kernel

def _p_Chart1_Step0_sub45 : List BankStep := [
  .divGuard 823 78 1,
  .divGuard 824 823 1,
  .divGuard 825 824 3,
  .divGuard 826 79 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub45 = true := by decide +kernel

def _p_Chart1_Step0_sub46 : List BankStep := [
  .divGuard 827 826 3,
  .divGuard 828 827 3,
  .divGuard 829 80 0,
  .divGuard 830 829 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub46 = true := by decide +kernel

def _p_Chart1_Step0_sub47 : List BankStep := [
  .divGuard 831 830 3,
  .divGuard 832 81 0,
  .divGuard 833 832 0,
  .divGuard 834 833 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub47 = true := by decide +kernel

def _p_Chart1_Step0_sub48 : List BankStep := [
  .divGuard 835 82 0,
  .divGuard 836 835 0,
  .divGuard 837 836 3,
  .divGuard 838 83 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub48 = true := by decide +kernel

def _p_Chart1_Step0_sub49 : List BankStep := [
  .divGuard 839 838 1,
  .divGuard 840 839 2,
  .divGuard 841 84 1,
  .divGuard 842 841 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub49 = true := by decide +kernel

def _p_Chart1_Step0_sub50 : List BankStep := [
  .divGuard 843 842 2,
  .divGuard 844 85 0,
  .divGuard 845 844 0,
  .divGuard 846 845 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub50 = true := by decide +kernel

def _p_Chart1_Step0_sub51 : List BankStep := [
  .divGuard 847 86 0,
  .divGuard 848 847 2,
  .divGuard 849 848 2,
  .divGuard 850 87 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub51 = true := by decide +kernel

def _p_Chart1_Step0_sub52 : List BankStep := [
  .divGuard 851 850 0,
  .divGuard 852 851 2,
  .divGuard 853 88 1,
  .divGuard 854 89 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub52 = true := by decide +kernel

def _p_Chart1_Step0_sub53 : List BankStep := [
  .divGuard 855 854 3,
  .divGuard 856 90 2,
  .divGuard 857 856 2,
  .divGuard 858 91 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub53 = true := by decide +kernel

def _p_Chart1_Step0_sub54 : List BankStep := [
  .divGuard 859 858 2,
  .divGuard 860 92 1,
  .divGuard 861 860 1,
  .divGuard 862 93 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub54 = true := by decide +kernel

def _p_Chart1_Step0_sub55 : List BankStep := [
  .divGuard 863 94 1,
  .divGuard 864 95 2,
  .divGuard 865 96 0,
  .divGuard 866 97 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub55 = true := by decide +kernel

def _p_Chart1_Step0_sub56 : List BankStep := [
  .divGuard 867 98 3,
  .divGuard 868 99 1,
  .divGuard 869 100 3,
  .divGuard 870 101 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub56 = true := by decide +kernel

def _p_Chart1_Step0_sub57 : List BankStep := [
  .divGuard 871 102 3,
  .divGuard 872 103 1,
  .divGuard 873 104 2,
  .divGuard 874 105 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub57 = true := by decide +kernel

def _p_Chart1_Step0_sub58 : List BankStep := [
  .divGuard 875 106 2,
  .divGuard 876 107 0,
  .divGuard 877 108 1,
  .divGuard 878 109 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub58 = true := by decide +kernel

def _p_Chart1_Step0_sub59 : List BankStep := [
  .divGuard 879 110 3,
  .divGuard 880 111 1,
  .divGuard 881 112 1,
  .divGuard 882 881 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub59 = true := by decide +kernel

def _p_Chart1_Step0_sub60 : List BankStep := [
  .divGuard 883 113 3,
  .divGuard 884 114 3,
  .divGuard 885 115 1,
  .divGuard 886 116 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub60 = true := by decide +kernel

def _p_Chart1_Step0_sub61 : List BankStep := [
  .divGuard 887 117 2,
  .divGuard 888 118 1,
  .divGuard 889 119 2,
  .divGuard 890 120 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub61 = true := by decide +kernel

def _p_Chart1_Step0_sub62 : List BankStep := [
  .divGuard 891 121 3,
  .divGuard 892 122 0,
  .divGuard 893 123 3,
  .divGuard 894 124 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub62 = true := by decide +kernel

def _p_Chart1_Step0_sub63 : List BankStep := [
  .divGuard 895 125 3,
  .divGuard 896 126 2,
  .divGuard 897 127 1,
  .divGuard 898 128 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub63 = true := by decide +kernel

def _p_Chart1_Step0_sub64 : List BankStep := [
  .divGuard 899 898 3,
  .divGuard 900 129 3,
  .divGuard 901 130 3,
  .divGuard 902 131 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub64 = true := by decide +kernel

def _p_Chart1_Step0_sub65 : List BankStep := [
  .divGuard 903 132 3,
  .divGuard 904 133 1,
  .divGuard 905 134 0,
  .divGuard 906 135 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub65 = true := by decide +kernel

def _p_Chart1_Step0_sub66 : List BankStep := [
  .divGuard 907 136 0,
  .divGuard 908 137 1,
  .divGuard 909 138 0,
  .divGuard 910 909 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub66 = true := by decide +kernel

def _p_Chart1_Step0_sub67 : List BankStep := [
  .divGuard 911 139 2,
  .divGuard 912 140 0,
  .divGuard 913 912 2,
  .divGuard 914 141 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub67 = true := by decide +kernel

def _p_Chart1_Step0_sub68 : List BankStep := [
  .divGuard 915 142 2,
  .divGuard 916 143 0,
  .divGuard 917 144 1,
  .divGuard 918 145 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub68 = true := by decide +kernel

def _p_Chart1_Step0_sub69 : List BankStep := [
  .divGuard 919 146 3,
  .divGuard 920 147 0,
  .divGuard 921 920 1,
  .divGuard 922 148 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub69 = true := by decide +kernel

def _p_Chart1_Step0_sub70 : List BankStep := [
  .divGuard 923 922 2,
  .divGuard 924 923 3,
  .divGuard 925 149 0,
  .divGuard 926 925 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub70 = true := by decide +kernel

def _p_Chart1_Step0_sub71 : List BankStep := [
  .divGuard 927 150 0,
  .divGuard 928 927 1,
  .divGuard 929 928 3,
  .divGuard 930 151 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub71 = true := by decide +kernel

def _p_Chart1_Step0_sub72 : List BankStep := [
  .divGuard 931 930 1,
  .divGuard 932 152 0,
  .divGuard 933 932 1,
  .divGuard 934 160 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub72 = true := by decide +kernel

def _p_Chart1_Step0_sub73 : List BankStep := [
  .divGuard 935 161 1,
  .divGuard 936 162 1,
  .divGuard 937 163 1,
  .divGuard 938 164 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub73 = true := by decide +kernel

def _p_Chart1_Step0_sub74 : List BankStep := [
  .divGuard 939 938 3,
  .divGuard 940 939 3,
  .divGuard 941 165 1,
  .divGuard 942 941 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub74 = true := by decide +kernel

def _p_Chart1_Step0_sub75 : List BankStep := [
  .divGuard 943 166 1,
  .divGuard 944 167 0,
  .divGuard 945 168 2,
  .divGuard 946 169 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub75 = true := by decide +kernel

def _p_Chart1_Step0_sub76 : List BankStep := [
  .divGuard 947 170 2,
  .divGuard 948 171 1,
  .divGuard 949 172 3,
  .divGuard 950 173 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub76 = true := by decide +kernel

def _p_Chart1_Step0_sub77 : List BankStep := [
  .divGuard 951 174 3,
  .divGuard 952 175 0,
  .divGuard 953 176 1,
  .divGuard 954 177 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub77 = true := by decide +kernel

def _p_Chart1_Step0_sub78 : List BankStep := [
  .divGuard 955 178 1,
  .divGuard 956 179 2,
  .divGuard 957 180 1,
  .divGuard 958 181 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub78 = true := by decide +kernel

def _p_Chart1_Step0_sub79 : List BankStep := [
  .divGuard 959 182 3,
  .divGuard 960 183 3,
  .divGuard 961 184 1,
  .divGuard 962 185 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub79 = true := by decide +kernel

def _p_Chart1_Step0_sub80 : List BankStep := [
  .divGuard 963 186 0,
  .divGuard 964 187 2,
  .divGuard 965 188 0,
  .divGuard 966 189 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub80 = true := by decide +kernel

def _p_Chart1_Step0_sub81 : List BankStep := [
  .divGuard 967 190 3,
  .divGuard 968 191 3,
  .divGuard 969 192 0,
  .divGuard 970 193 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub81 = true := by decide +kernel

def _p_Chart1_Step0_sub82 : List BankStep := [
  .divGuard 971 194 1,
  .divGuard 972 195 0,
  .divGuard 973 196 0,
  .divGuard 974 197 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub82 = true := by decide +kernel

def _p_Chart1_Step0_sub83 : List BankStep := [
  .divGuard 975 198 0,
  .divGuard 976 199 0,
  .divGuard 977 200 0,
  .divGuard 978 201 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub83 = true := by decide +kernel

def _p_Chart1_Step0_sub84 : List BankStep := [
  .divGuard 979 202 3,
  .divGuard 980 203 3,
  .divGuard 981 204 0,
  .divGuard 982 205 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub84 = true := by decide +kernel

def _p_Chart1_Step0_sub85 : List BankStep := [
  .divGuard 983 206 0,
  .divGuard 984 207 3,
  .divGuard 985 208 3,
  .divGuard 986 209 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub85 = true := by decide +kernel

def _p_Chart1_Step0_sub86 : List BankStep := [
  .divGuard 987 210 2,
  .divGuard 988 211 0,
  .divGuard 989 212 0,
  .divGuard 990 213 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub86 = true := by decide +kernel

def _p_Chart1_Step0_sub87 : List BankStep := [
  .divGuard 991 214 2,
  .divGuard 992 215 1,
  .divGuard 993 216 2,
  .divGuard 994 217 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub87 = true := by decide +kernel

def _p_Chart1_Step0_sub88 : List BankStep := [
  .divGuard 995 218 2,
  .divGuard 996 219 1,
  .divGuard 997 220 0,
  .divGuard 998 221 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub88 = true := by decide +kernel

def _p_Chart1_Step0_sub89 : List BankStep := [
  .divGuard 999 222 2,
  .divGuard 1000 223 2,
  .divGuard 1001 224 1,
  .divGuard 1002 225 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub89 = true := by decide +kernel

def _p_Chart1_Step0_sub90 : List BankStep := [
  .divGuard 1003 226 2,
  .divGuard 1004 227 0,
  .divGuard 1005 228 1,
  .divGuard 1006 229 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub90 = true := by decide +kernel

def _p_Chart1_Step0_sub91 : List BankStep := [
  .divGuard 1007 230 3,
  .divGuard 1008 231 1,
  .divGuard 1009 232 0,
  .divGuard 1010 233 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub91 = true := by decide +kernel

def _p_Chart1_Step0_sub92 : List BankStep := [
  .divGuard 1011 234 2,
  .divGuard 1012 235 1,
  .divGuard 1013 236 1,
  .divGuard 1014 237 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub92 = true := by decide +kernel

def _p_Chart1_Step0_sub93 : List BankStep := [
  .divGuard 1015 238 2,
  .divGuard 1016 239 2,
  .divGuard 1017 240 3,
  .divGuard 1018 241 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub93 = true := by decide +kernel

def _p_Chart1_Step0_sub94 : List BankStep := [
  .divGuard 1019 242 0,
  .divGuard 1020 243 0,
  .divGuard 1021 244 1,
  .divGuard 1022 245 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub94 = true := by decide +kernel

def _p_Chart1_Step0_sub95 : List BankStep := [
  .divGuard 1023 246 0,
  .divGuard 1024 247 0,
  .divGuard 1025 248 1,
  .divGuard 1026 249 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub95 = true := by decide +kernel

def _p_Chart1_Step0_sub96 : List BankStep := [
  .divGuard 1027 250 3,
  .divGuard 1028 251 1,
  .divGuard 1029 252 3,
  .divGuard 1030 253 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub96 = true := by decide +kernel

def _p_Chart1_Step0_sub97 : List BankStep := [
  .divGuard 1031 254 0,
  .divGuard 1032 255 0,
  .divGuard 1033 256 0,
  .divGuard 1034 257 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub97 = true := by decide +kernel

def _p_Chart1_Step0_sub98 : List BankStep := [
  .divGuard 1035 258 0,
  .divGuard 1036 1035 1,
  .divGuard 1037 259 3,
  .divGuard 1038 260 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub98 = true := by decide +kernel

def _p_Chart1_Step0_sub99 : List BankStep := [
  .divGuard 1039 261 3,
  .divGuard 1040 262 3,
  .divGuard 1041 263 3,
  .divGuard 1042 264 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step0_sub99 = true := by decide +kernel

def stepChunk0 : List BankStep := _p_Chart1_Step0_sub0 ++ _p_Chart1_Step0_sub1 ++ _p_Chart1_Step0_sub2 ++ _p_Chart1_Step0_sub3 ++ _p_Chart1_Step0_sub4 ++ _p_Chart1_Step0_sub5 ++ _p_Chart1_Step0_sub6 ++ _p_Chart1_Step0_sub7 ++ _p_Chart1_Step0_sub8 ++ _p_Chart1_Step0_sub9 ++ _p_Chart1_Step0_sub10 ++ _p_Chart1_Step0_sub11 ++ _p_Chart1_Step0_sub12 ++ _p_Chart1_Step0_sub13 ++ _p_Chart1_Step0_sub14 ++ _p_Chart1_Step0_sub15 ++ _p_Chart1_Step0_sub16 ++ _p_Chart1_Step0_sub17 ++ _p_Chart1_Step0_sub18 ++ _p_Chart1_Step0_sub19 ++ _p_Chart1_Step0_sub20 ++ _p_Chart1_Step0_sub21 ++ _p_Chart1_Step0_sub22 ++ _p_Chart1_Step0_sub23 ++ _p_Chart1_Step0_sub24 ++ _p_Chart1_Step0_sub25 ++ _p_Chart1_Step0_sub26 ++ _p_Chart1_Step0_sub27 ++ _p_Chart1_Step0_sub28 ++ _p_Chart1_Step0_sub29 ++ _p_Chart1_Step0_sub30 ++ _p_Chart1_Step0_sub31 ++ _p_Chart1_Step0_sub32 ++ _p_Chart1_Step0_sub33 ++ _p_Chart1_Step0_sub34 ++ _p_Chart1_Step0_sub35 ++ _p_Chart1_Step0_sub36 ++ _p_Chart1_Step0_sub37 ++ _p_Chart1_Step0_sub38 ++ _p_Chart1_Step0_sub39 ++ _p_Chart1_Step0_sub40 ++ _p_Chart1_Step0_sub41 ++ _p_Chart1_Step0_sub42 ++ _p_Chart1_Step0_sub43 ++ _p_Chart1_Step0_sub44 ++ _p_Chart1_Step0_sub45 ++ _p_Chart1_Step0_sub46 ++ _p_Chart1_Step0_sub47 ++ _p_Chart1_Step0_sub48 ++ _p_Chart1_Step0_sub49 ++ _p_Chart1_Step0_sub50 ++ _p_Chart1_Step0_sub51 ++ _p_Chart1_Step0_sub52 ++ _p_Chart1_Step0_sub53 ++ _p_Chart1_Step0_sub54 ++ _p_Chart1_Step0_sub55 ++ _p_Chart1_Step0_sub56 ++ _p_Chart1_Step0_sub57 ++ _p_Chart1_Step0_sub58 ++ _p_Chart1_Step0_sub59 ++ _p_Chart1_Step0_sub60 ++ _p_Chart1_Step0_sub61 ++ _p_Chart1_Step0_sub62 ++ _p_Chart1_Step0_sub63 ++ _p_Chart1_Step0_sub64 ++ _p_Chart1_Step0_sub65 ++ _p_Chart1_Step0_sub66 ++ _p_Chart1_Step0_sub67 ++ _p_Chart1_Step0_sub68 ++ _p_Chart1_Step0_sub69 ++ _p_Chart1_Step0_sub70 ++ _p_Chart1_Step0_sub71 ++ _p_Chart1_Step0_sub72 ++ _p_Chart1_Step0_sub73 ++ _p_Chart1_Step0_sub74 ++ _p_Chart1_Step0_sub75 ++ _p_Chart1_Step0_sub76 ++ _p_Chart1_Step0_sub77 ++ _p_Chart1_Step0_sub78 ++ _p_Chart1_Step0_sub79 ++ _p_Chart1_Step0_sub80 ++ _p_Chart1_Step0_sub81 ++ _p_Chart1_Step0_sub82 ++ _p_Chart1_Step0_sub83 ++ _p_Chart1_Step0_sub84 ++ _p_Chart1_Step0_sub85 ++ _p_Chart1_Step0_sub86 ++ _p_Chart1_Step0_sub87 ++ _p_Chart1_Step0_sub88 ++ _p_Chart1_Step0_sub89 ++ _p_Chart1_Step0_sub90 ++ _p_Chart1_Step0_sub91 ++ _p_Chart1_Step0_sub92 ++ _p_Chart1_Step0_sub93 ++ _p_Chart1_Step0_sub94 ++ _p_Chart1_Step0_sub95 ++ _p_Chart1_Step0_sub96 ++ _p_Chart1_Step0_sub97 ++ _p_Chart1_Step0_sub98 ++ _p_Chart1_Step0_sub99

theorem step0_ok : checkStepChunk bank (deg3Guards 1) stepChunk0 = true := by
  unfold stepChunk0 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
