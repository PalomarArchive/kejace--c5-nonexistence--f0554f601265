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
  .divGuard 643 0 3,
  .divGuard 644 643 3,
  .divGuard 645 1 2,
  .divGuard 646 645 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .divGuard 647 2 1,
  .divGuard 648 647 1,
  .divGuard 649 3 0,
  .divGuard 650 649 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .divGuard 651 4 3,
  .divGuard 652 651 3,
  .divGuard 653 5 2,
  .divGuard 654 653 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 655 6 1,
  .divGuard 656 655 1,
  .divGuard 657 7 3,
  .divGuard 658 657 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 659 8 2,
  .divGuard 660 659 2,
  .divGuard 661 9 0,
  .divGuard 662 661 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .divGuard 663 10 3,
  .divGuard 664 663 3,
  .divGuard 665 11 2,
  .divGuard 666 665 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .divGuard 667 12 3,
  .divGuard 668 667 3,
  .divGuard 669 13 1,
  .divGuard 670 669 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .divGuard 671 14 0,
  .divGuard 672 671 0,
  .divGuard 673 15 3,
  .divGuard 674 673 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .divGuard 675 16 1,
  .divGuard 676 675 1,
  .divGuard 677 17 3,
  .divGuard 678 677 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .divGuard 679 18 0,
  .divGuard 680 679 0,
  .divGuard 681 19 2,
  .divGuard 682 681 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .divGuard 683 20 1,
  .divGuard 684 683 1,
  .divGuard 685 21 0,
  .divGuard 686 685 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .divGuard 687 22 2,
  .divGuard 688 687 2,
  .divGuard 689 23 1,
  .divGuard 690 689 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .divGuard 691 24 2,
  .divGuard 692 691 2,
  .divGuard 693 25 1,
  .divGuard 694 693 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .divGuard 695 26 0,
  .divGuard 696 695 0,
  .divGuard 697 27 3,
  .divGuard 698 697 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .divGuard 699 28 1,
  .divGuard 700 699 3,
  .divGuard 701 29 1,
  .divGuard 702 701 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .divGuard 703 30 0,
  .divGuard 704 703 2,
  .divGuard 705 31 2,
  .divGuard 706 705 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .divGuard 707 32 0,
  .divGuard 708 707 2,
  .divGuard 709 33 1,
  .divGuard 710 709 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .divGuard 711 34 1,
  .divGuard 712 35 0,
  .divGuard 713 36 0,
  .divGuard 714 37 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .divGuard 715 38 0,
  .divGuard 716 39 1,
  .divGuard 717 40 2,
  .divGuard 718 41 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .divGuard 719 718 3,
  .divGuard 720 42 0,
  .divGuard 721 720 3,
  .divGuard 722 43 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .divGuard 723 722 2,
  .divGuard 724 44 0,
  .divGuard 725 724 2,
  .divGuard 726 725 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .divGuard 727 45 1,
  .divGuard 728 727 3,
  .divGuard 729 46 1,
  .divGuard 730 729 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .divGuard 731 47 1,
  .divGuard 732 731 2,
  .divGuard 733 48 2,
  .divGuard 734 733 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .divGuard 735 734 3,
  .divGuard 736 49 2,
  .divGuard 737 736 3,
  .divGuard 738 737 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .divGuard 739 50 1,
  .divGuard 740 739 1,
  .divGuard 741 740 3,
  .divGuard 742 51 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .divGuard 743 742 3,
  .divGuard 744 743 3,
  .divGuard 745 52 0,
  .divGuard 746 745 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .divGuard 747 746 3,
  .divGuard 748 53 0,
  .divGuard 749 748 3,
  .divGuard 750 749 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .divGuard 751 54 1,
  .divGuard 752 751 1,
  .divGuard 753 752 2,
  .divGuard 754 55 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .divGuard 755 754 2,
  .divGuard 756 755 2,
  .divGuard 757 56 0,
  .divGuard 758 757 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .divGuard 759 758 2,
  .divGuard 760 57 0,
  .divGuard 761 760 2,
  .divGuard 762 761 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .divGuard 763 58 0,
  .divGuard 764 763 0,
  .divGuard 765 764 1,
  .divGuard 766 59 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .divGuard 767 766 1,
  .divGuard 768 767 1,
  .divGuard 769 60 2,
  .divGuard 770 769 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .divGuard 771 770 3,
  .divGuard 772 61 2,
  .divGuard 773 772 3,
  .divGuard 774 773 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .divGuard 775 62 1,
  .divGuard 776 775 3,
  .divGuard 777 776 3,
  .divGuard 778 63 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .divGuard 779 778 3,
  .divGuard 780 779 3,
  .divGuard 781 64 0,
  .divGuard 782 781 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .divGuard 783 782 2,
  .divGuard 784 65 0,
  .divGuard 785 784 1,
  .divGuard 786 785 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .divGuard 787 66 2,
  .divGuard 788 787 2,
  .divGuard 789 788 3,
  .divGuard 790 67 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .divGuard 791 790 3,
  .divGuard 792 791 3,
  .divGuard 793 68 0,
  .divGuard 794 793 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .divGuard 795 794 3,
  .divGuard 796 69 0,
  .divGuard 797 796 2,
  .divGuard 798 797 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .divGuard 799 70 2,
  .divGuard 800 799 2,
  .divGuard 801 800 3,
  .divGuard 802 71 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .divGuard 803 802 1,
  .divGuard 804 803 3,
  .divGuard 805 72 1,
  .divGuard 806 805 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .divGuard 807 806 3,
  .divGuard 808 73 0,
  .divGuard 809 808 3,
  .divGuard 810 809 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .divGuard 811 74 1,
  .divGuard 812 811 1,
  .divGuard 813 812 2,
  .divGuard 814 75 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .divGuard 815 814 3,
  .divGuard 816 815 3,
  .divGuard 817 76 1,
  .divGuard 818 817 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .divGuard 819 818 3,
  .divGuard 820 77 1,
  .divGuard 821 820 1,
  .divGuard 822 821 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .divGuard 823 78 1,
  .divGuard 824 823 1,
  .divGuard 825 824 3,
  .divGuard 826 79 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .divGuard 827 826 3,
  .divGuard 828 827 3,
  .divGuard 829 80 0,
  .divGuard 830 829 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .divGuard 831 830 3,
  .divGuard 832 81 0,
  .divGuard 833 832 0,
  .divGuard 834 833 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .divGuard 835 82 0,
  .divGuard 836 835 0,
  .divGuard 837 836 3,
  .divGuard 838 83 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .divGuard 839 838 1,
  .divGuard 840 839 2,
  .divGuard 841 84 1,
  .divGuard 842 841 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .divGuard 843 842 2,
  .divGuard 844 85 0,
  .divGuard 845 844 0,
  .divGuard 846 845 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .divGuard 847 86 0,
  .divGuard 848 847 2,
  .divGuard 849 848 2,
  .divGuard 850 87 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .divGuard 851 850 0,
  .divGuard 852 851 2,
  .divGuard 853 88 1,
  .divGuard 854 89 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .divGuard 855 854 3,
  .divGuard 856 90 2,
  .divGuard 857 856 2,
  .divGuard 858 91 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .divGuard 859 858 2,
  .divGuard 860 92 1,
  .divGuard 861 860 1,
  .divGuard 862 93 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .divGuard 863 94 1,
  .divGuard 864 95 2,
  .divGuard 865 96 0,
  .divGuard 866 97 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .divGuard 867 98 3,
  .divGuard 868 99 1,
  .divGuard 869 100 3,
  .divGuard 870 101 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .divGuard 871 102 3,
  .divGuard 872 103 1,
  .divGuard 873 104 2,
  .divGuard 874 105 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .divGuard 875 106 2,
  .divGuard 876 107 0,
  .divGuard 877 108 1,
  .divGuard 878 109 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .divGuard 879 110 3,
  .divGuard 880 111 1,
  .divGuard 881 112 1,
  .divGuard 882 881 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .divGuard 883 113 3,
  .divGuard 884 114 3,
  .divGuard 885 115 1,
  .divGuard 886 116 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .divGuard 887 117 2,
  .divGuard 888 118 1,
  .divGuard 889 119 2,
  .divGuard 890 120 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .divGuard 891 121 3,
  .divGuard 892 122 0,
  .divGuard 893 123 3,
  .divGuard 894 124 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .divGuard 895 125 3,
  .divGuard 896 126 2,
  .divGuard 897 127 1,
  .divGuard 898 128 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .divGuard 899 898 3,
  .divGuard 900 129 3,
  .divGuard 901 130 3,
  .divGuard 902 131 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .divGuard 903 132 3,
  .divGuard 904 133 1,
  .divGuard 905 134 0,
  .divGuard 906 135 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .divGuard 907 136 0,
  .divGuard 908 137 1,
  .divGuard 909 138 0,
  .divGuard 910 909 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .divGuard 911 139 2,
  .divGuard 912 140 0,
  .divGuard 913 912 2,
  .divGuard 914 141 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .divGuard 915 142 2,
  .divGuard 916 143 0,
  .divGuard 917 144 1,
  .divGuard 918 145 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .divGuard 919 146 3,
  .divGuard 920 147 0,
  .divGuard 921 920 1,
  .divGuard 922 148 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .divGuard 923 922 2,
  .divGuard 924 923 3,
  .divGuard 925 149 0,
  .divGuard 926 925 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .divGuard 927 150 0,
  .divGuard 928 927 1,
  .divGuard 929 928 3,
  .divGuard 930 151 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .divGuard 931 930 1,
  .divGuard 932 152 0,
  .divGuard 933 932 1,
  .divGuard 934 160 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .divGuard 935 161 1,
  .divGuard 936 162 1,
  .divGuard 937 163 1,
  .divGuard 938 164 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .divGuard 939 938 3,
  .divGuard 940 939 3,
  .divGuard 941 165 1,
  .divGuard 942 941 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .divGuard 943 166 1,
  .divGuard 944 167 0,
  .divGuard 945 168 2,
  .divGuard 946 169 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .divGuard 947 170 2,
  .divGuard 948 171 1,
  .divGuard 949 172 3,
  .divGuard 950 173 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .divGuard 951 174 3,
  .divGuard 952 175 0,
  .divGuard 953 176 1,
  .divGuard 954 177 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .divGuard 955 178 1,
  .divGuard 956 179 2,
  .divGuard 957 180 1,
  .divGuard 958 181 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .divGuard 959 182 3,
  .divGuard 960 183 3,
  .divGuard 961 184 1,
  .divGuard 962 185 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .divGuard 963 186 0,
  .divGuard 964 187 2,
  .divGuard 965 188 0,
  .divGuard 966 189 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .divGuard 967 190 3,
  .divGuard 968 191 3,
  .divGuard 969 192 0,
  .divGuard 970 193 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .divGuard 971 194 1,
  .divGuard 972 195 0,
  .divGuard 973 196 0,
  .divGuard 974 197 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .divGuard 975 198 0,
  .divGuard 976 199 0,
  .divGuard 977 200 0,
  .divGuard 978 201 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .divGuard 979 202 3,
  .divGuard 980 203 3,
  .divGuard 981 204 0,
  .divGuard 982 205 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .divGuard 983 206 0,
  .divGuard 984 207 3,
  .divGuard 985 208 3,
  .divGuard 986 209 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .divGuard 987 210 2,
  .divGuard 988 211 0,
  .divGuard 989 212 0,
  .divGuard 990 213 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .divGuard 991 214 2,
  .divGuard 992 215 1,
  .divGuard 993 216 2,
  .divGuard 994 217 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .divGuard 995 218 2,
  .divGuard 996 219 1,
  .divGuard 997 220 0,
  .divGuard 998 221 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .divGuard 999 222 2,
  .divGuard 1000 223 2,
  .divGuard 1001 224 1,
  .divGuard 1002 225 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .divGuard 1003 226 2,
  .divGuard 1004 227 0,
  .divGuard 1005 228 1,
  .divGuard 1006 229 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .divGuard 1007 230 3,
  .divGuard 1008 231 1,
  .divGuard 1009 232 0,
  .divGuard 1010 233 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .divGuard 1011 234 2,
  .divGuard 1012 235 1,
  .divGuard 1013 236 1,
  .divGuard 1014 237 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .divGuard 1015 238 2,
  .divGuard 1016 239 2,
  .divGuard 1017 240 3,
  .divGuard 1018 241 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .divGuard 1019 242 0,
  .divGuard 1020 243 0,
  .divGuard 1021 244 1,
  .divGuard 1022 245 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .divGuard 1023 246 0,
  .divGuard 1024 247 0,
  .divGuard 1025 248 1,
  .divGuard 1026 249 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .divGuard 1027 250 3,
  .divGuard 1028 251 1,
  .divGuard 1029 252 3,
  .divGuard 1030 253 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .divGuard 1031 254 0,
  .divGuard 1032 255 0,
  .divGuard 1033 256 0,
  .divGuard 1034 257 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .divGuard 1035 258 0,
  .divGuard 1036 1035 1,
  .divGuard 1037 259 3,
  .divGuard 1038 260 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .divGuard 1039 261 3,
  .divGuard 1040 262 3,
  .divGuard 1041 263 3,
  .divGuard 1042 264 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk0 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step0_ok : checkStepChunk bank (deg3Guards 1) stepChunk0 = true := by
  unfold stepChunk0 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
