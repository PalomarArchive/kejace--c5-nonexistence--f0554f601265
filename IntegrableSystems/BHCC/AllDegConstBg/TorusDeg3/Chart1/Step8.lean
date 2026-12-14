module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step8_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step8_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step8_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step8_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step8_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step8_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step8_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step8_sub0 : List BankStep := [
  .comb 3843 [(3503,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3316,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3844 [(2728,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3316,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3845 [(3139,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3316,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3846 [(3032,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3316,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub0 = true := by decide +kernel

def _p_Chart1_Step8_sub1 : List BankStep := [
  .comb 3847 [(3756,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3316,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3848 [(3839,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3833,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])],
  .comb 3849 [(3142,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3850 [(3325,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub1 = true := by decide +kernel

def _p_Chart1_Step8_sub2 : List BankStep := [
  .comb 3851 [(3240,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3852 [(3842,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3853 [(3468,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 3854 [(3244,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub2 = true := by decide +kernel

def _p_Chart1_Step8_sub3 : List BankStep := [
  .comb 3855 [(2855,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3856 [(3197,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3857 [(3471,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 3858 [(3505,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub3 = true := by decide +kernel

def _p_Chart1_Step8_sub4 : List BankStep := [
  .comb 3859 [(3722,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3860 [(3782,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3861 [(2732,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3317,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3862 [(3856,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3850,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub4 = true := by decide +kernel

def _p_Chart1_Step8_sub5 : List BankStep := [
  .comb 3863 [(2823,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3864 [(2824,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3865 [(3222,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 3866 [(3457,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub5 = true := by decide +kernel

def _p_Chart1_Step8_sub6 : List BankStep := [
  .comb 3867 [(3509,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3868 [(2704,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3869 [(3747,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3870 [(2916,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub6 = true := by decide +kernel

def _p_Chart1_Step8_sub7 : List BankStep := [
  .comb 3871 [(2927,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3872 [(3766,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 3873 [(2710,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3874 [(2700,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub7 = true := by decide +kernel

def _p_Chart1_Step8_sub8 : List BankStep := [
  .comb 3875 [(3150,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3876 [(3360,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3877 [(3775,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 3878 [(3793,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2696,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub8 = true := by decide +kernel

def _p_Chart1_Step8_sub9 : List BankStep := [
  .comb 3879 [(3219,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3880 [(2605,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3881 [(2827,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3882 [(3456,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub9 = true := by decide +kernel

def _p_Chart1_Step8_sub10 : List BankStep := [
  .comb 3883 [(3518,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3884 [(3126,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3885 [(3723,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 3886 [(3825,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub10 = true := by decide +kernel

def _p_Chart1_Step8_sub11 : List BankStep := [
  .comb 3887 [(2483,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])],
  .comb 3888 [(2500,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3889 [(2741,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3890 [(3667,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub11 = true := by decide +kernel

def _p_Chart1_Step8_sub12 : List BankStep := [
  .comb 3891 [(3810,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3892 [(3735,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3116,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 3893 [(3453,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3894 [(3454,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub12 = true := by decide +kernel

def _p_Chart1_Step8_sub13 : List BankStep := [
  .comb 3895 [(2607,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3896 [(3507,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3897 [(3463,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3898 [(3326,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub13 = true := by decide +kernel

def _p_Chart1_Step8_sub14 : List BankStep := [
  .comb 3899 [(3846,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3900 [(3327,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3901 [(2320,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3902 [(3695,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub14 = true := by decide +kernel

def _p_Chart1_Step8_sub15 : List BankStep := [
  .comb 3903 [(2323,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3904 [(3698,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 3905 [(2310,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])],
  .comb 3906 [(3851,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub15 = true := by decide +kernel

def _p_Chart1_Step8_sub16 : List BankStep := [
  .comb 3907 [(3147,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3908 [(3202,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3318,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3909 [(3013,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3910 [(3880,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub16 = true := by decide +kernel

def _p_Chart1_Step8_sub17 : List BankStep := [
  .comb 3911 [(3895,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 3912 [(2608,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3913 [(3270,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3914 [(2316,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub17 = true := by decide +kernel

def _p_Chart1_Step8_sub18 : List BankStep := [
  .comb 3915 [(2492,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3916 [(3029,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3917 [(3726,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 3918 [(3524,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub18 = true := by decide +kernel

def _p_Chart1_Step8_sub19 : List BankStep := [
  .comb 3919 [(3696,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 3920 [(2998,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3921 [(3307,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3922 [(2964,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2306,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub19 = true := by decide +kernel

def _p_Chart1_Step8_sub20 : List BankStep := [
  .comb 3923 [(3920,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3914,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])],
  .comb 3924 [(3909,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3925 [(3864,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3926 [(3879,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub20 = true := by decide +kernel

def _p_Chart1_Step8_sub21 : List BankStep := [
  .comb 3927 [(3017,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3928 [(3274,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3929 [(2494,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3930 [(2926,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub21 = true := by decide +kernel

def _p_Chart1_Step8_sub22 : List BankStep := [
  .comb 3931 [(3034,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3932 [(3522,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3933 [(3787,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 3934 [(3733,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub22 = true := by decide +kernel

def _p_Chart1_Step8_sub23 : List BankStep := [
  .comb 3935 [(3590,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3936 [(3001,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3937 [(3308,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2480,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 3938 [(3936,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3929,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub23 = true := by decide +kernel

def _p_Chart1_Step8_sub24 : List BankStep := [
  .comb 3939 [(3935,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3929,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])],
  .comb 3940 [(3881,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 3941 [(2829,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3942 [(3455,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub24 = true := by decide +kernel

def _p_Chart1_Step8_sub25 : List BankStep := [
  .comb 3943 [(3517,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3944 [(3284,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3945 [(2496,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3946 [(3476,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub25 = true := by decide +kernel

def _p_Chart1_Step8_sub26 : List BankStep := [
  .comb 3947 [(3622,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3948 [(3433,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3949 [(3921,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3950 [(3748,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub26 = true := by decide +kernel

def _p_Chart1_Step8_sub27 : List BankStep := [
  .comb 3951 [(3719,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2481,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 3952 [(3948,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3945,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3953 [(3863,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3954 [(3220,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub27 = true := by decide +kernel

def _p_Chart1_Step8_sub28 : List BankStep := [
  .comb 3955 [(3893,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 3956 [(2828,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3957 [(3271,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3958 [(2318,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub28 = true := by decide +kernel

def _p_Chart1_Step8_sub29 : List BankStep := [
  .comb 3959 [(3753,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 3960 [(3523,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3961 [(3621,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3962 [(3238,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub29 = true := by decide +kernel

def _p_Chart1_Step8_sub30 : List BankStep := [
  .comb 3963 [(3199,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3964 [(3949,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3965 [(3691,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2308,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 3966 [(3963,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3958,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub30 = true := by decide +kernel

def _p_Chart1_Step8_sub31 : List BankStep := [
  .comb 3967 [(3954,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3968 [(3940,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3969 [(3865,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3970 [(3225,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub31 = true := by decide +kernel

def _p_Chart1_Step8_sub32 : List BankStep := [
  .comb 3971 [(3282,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3972 [(2705,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3973 [(3521,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3974 [(3242,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub32 = true := by decide +kernel

def _p_Chart1_Step8_sub33 : List BankStep := [
  .comb 3975 [(3668,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3976 [(3544,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 3977 [(3647,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3978 [(3826,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub33 = true := by decide +kernel

def _p_Chart1_Step8_sub34 : List BankStep := [
  .comb 3979 [(3767,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2697,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 3980 [(3975,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3972,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 3981 [(3955,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 3982 [(3942,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub34 = true := by decide +kernel

def _p_Chart1_Step8_sub35 : List BankStep := [
  .comb 3983 [(3866,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 3984 [(3672,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 3985 [(3510,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3986 [(3288,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub35 = true := by decide +kernel

def _p_Chart1_Step8_sub36 : List BankStep := [
  .comb 3987 [(2708,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3988 [(3478,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 3989 [(3770,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 3990 [(3976,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub36 = true := by decide +kernel

def _p_Chart1_Step8_sub37 : List BankStep := [
  .comb 3991 [(3437,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3992 [(3585,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 3993 [(3855,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2698,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 3994 [(3991,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(3987,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub37 = true := by decide +kernel

def _p_Chart1_Step8_sub38 : List BankStep := [
  .comb 3995 [(3926,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 3996 [(3969,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 3997 [(3223,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 3998 [(3460,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub38 = true := by decide +kernel

def _p_Chart1_Step8_sub39 : List BankStep := [
  .comb 3999 [(3511,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4000 [(2885,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4001 [(3806,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4002 [(3777,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub39 = true := by decide +kernel

def _p_Chart1_Step8_sub40 : List BankStep := [
  .comb 4003 [(3485,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 4004 [(2928,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4005 [(3118,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])],
  .comb 4006 [(3545,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub40 = true := by decide +kernel

def _p_Chart1_Step8_sub41 : List BankStep := [
  .comb 4007 [(3682,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4008 [(3440,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2918,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4009 [(4008,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(4004,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])],
  .comb 4010 [(3894,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub41 = true := by decide +kernel

def _p_Chart1_Step8_sub42 : List BankStep := [
  .comb 4011 [(3882,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4012 [(3459,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4013 [(3998,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4014 [(3513,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub42 = true := by decide +kernel

def _p_Chart1_Step8_sub43 : List BankStep := [
  .comb 4015 [(2888,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4016 [(3854,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4017 [(3821,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 4018 [(3487,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub43 = true := by decide +kernel

def _p_Chart1_Step8_sub44 : List BankStep := [
  .comb 4019 [(3990,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 4020 [(3130,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4021 [(3332,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4022 [(3442,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub44 = true := by decide +kernel

def _p_Chart1_Step8_sub45 : List BankStep := [
  .comb 4023 [(3652,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4024 [(3587,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3119,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4025 [(4022,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(4020,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4026 [(4023,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(4020,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub45 = true := by decide +kernel

def _p_Chart1_Step8_sub46 : List BankStep := [
  .comb 4027 [(3924,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4028 [(3953,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 4029 [(3506,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4030 [(3792,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub46 = true := by decide +kernel

def _p_Chart1_Step8_sub47 : List BankStep := [
  .comb 4031 [(3897,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 4032 [(3021,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4033 [(2317,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4034 [(2925,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub47 = true := by decide +kernel

def _p_Chart1_Step8_sub48 : List BankStep := [
  .comb 4035 [(3031,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4036 [(3783,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4037 [(3525,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4038 [(3699,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub48 = true := by decide +kernel

def _p_Chart1_Step8_sub49 : List BankStep := [
  .comb 4039 [(2999,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4040 [(4006,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2307,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 4041 [(4039,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4033,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])],
  .comb 4042 [(3967,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub49 = true := by decide +kernel

def _p_Chart1_Step8_sub50 : List BankStep := [
  .comb 4043 [(3910,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4044 [(4010,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 4045 [(2874,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4046 [(3830,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub50 = true := by decide +kernel

def _p_Chart1_Step8_sub51 : List BankStep := [
  .comb 4047 [(3229,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4048 [(2319,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4049 [(3814,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4050 [(3520,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub51 = true := by decide +kernel

def _p_Chart1_Step8_sub52 : List BankStep := [
  .comb 4051 [(3239,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4052 [(3666,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4053 [(3201,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4054 [(4040,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub52 = true := by decide +kernel

def _p_Chart1_Step8_sub53 : List BankStep := [
  .comb 4055 [(3705,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2309,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 4056 [(4053,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4048,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])],
  .comb 4057 [(2772,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4058 [(3408,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1),_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub53 = true := by decide +kernel

def _p_Chart1_Step8_sub54 : List BankStep := [
  .comb 4059 [(3911,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 4060 [(3982,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 4061 [(4011,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 4062 [(3508,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub54 = true := by decide +kernel

def _p_Chart1_Step8_sub55 : List BankStep := [
  .comb 4063 [(3859,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4064 [(3464,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4065 [(3285,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4066 [(2498,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub55 = true := by decide +kernel

def _p_Chart1_Step8_sub56 : List BankStep := [
  .comb 4067 [(3477,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 4068 [(3737,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 4069 [(3591,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4070 [(3435,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub56 = true := by decide +kernel

def _p_Chart1_Step8_sub57 : List BankStep := [
  .comb 4071 [(3582,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4072 [(3937,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4073 [(3836,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2482,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4074 [(4070,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4066,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub57 = true := by decide +kernel

def _p_Chart1_Step8_sub58 : List BankStep := [
  .comb 4075 [(4069,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4066,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])],
  .comb 4076 [(3983,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 4077 [(4013,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 4078 [(3860,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub58 = true := by decide +kernel

def _p_Chart1_Step8_sub59 : List BankStep := [
  .comb 4079 [(4031,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 4080 [(3512,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4081 [(3465,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4082 [(2887,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub59 = true := by decide +kernel

def _p_Chart1_Step8_sub60 : List BankStep := [
  .comb 4083 [(3835,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4084 [(3799,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 4085 [(3486,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 4086 [(2930,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub60 = true := by decide +kernel

def _p_Chart1_Step8_sub61 : List BankStep := [
  .comb 4087 [(4072,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4088 [(3331,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4089 [(3441,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0]),(2919,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4090 [(4089,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4086,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub61 = true := by decide +kernel

def _p_Chart1_Step8_sub62 : List BankStep := [
  .comb 4091 [(3912,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4092 [(2785,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4093 [(2566,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4094 [(3627,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub62 = true := by decide +kernel

def _p_Chart1_Step8_sub63 : List BankStep := [
  .comb 4095 [(3195,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 2 3 1)])],
  .comb 4096 [(3966,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4097 [(3980,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 2)])],
  .divGuard 4098 4097 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub63 = true := by decide +kernel

def _p_Chart1_Step8_sub64 : List BankStep := [
  .comb 4099 [(3624,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2706,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 2 3 1)])],
  .comb 4100 [(3956,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4101 [(2786,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 4102 [(2990,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub64 = true := by decide +kernel

def _p_Chart1_Step8_sub65 : List BankStep := [
  .comb 4103 [(2994,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 2 3 1)])],
  .comb 4104 [(3923,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4105 [(3939,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .divGuard 4106 4105 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub65 = true := by decide +kernel

def _p_Chart1_Step8_sub66 : List BankStep := [
  .divGuard 4107 4106 3,
  .comb 4108 [(3889,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4109 [(3938,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 2)])],
  .divGuard 4110 4109 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub66 = true := by decide +kernel

def _p_Chart1_Step8_sub67 : List BankStep := [
  .comb 4111 [(3310,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 2 3 1)])],
  .comb 4112 [(3594,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 2 3 1)])],
  .comb 4113 [(3608,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2495,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4114 [(2978,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1),_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub67 = true := by decide +kernel

def _p_Chart1_Step8_sub68 : List BankStep := [
  .comb 4115 [(2939,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4116 [(3752,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4117 [(2519,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4118 [(3844,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub68 = true := by decide +kernel

def _p_Chart1_Step8_sub69 : List BankStep := [
  .comb 4119 [(4103,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4120 [(4110,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4121 [(3595,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4122 [(4027,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 2),_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub69 = true := by decide +kernel

def _p_Chart1_Step8_sub70 : List BankStep := [
  .comb 4123 [(3995,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 2)])],
  .comb 4124 [(3927,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 4125 [(3604,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0])],
  .divGuard 4126 4125 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub70 = true := by decide +kernel

def _p_Chart1_Step8_sub71 : List BankStep := [
  .comb 4127 [(3916,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 2)])],
  .comb 4128 [(4035,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 2 3 1)])],
  .comb 4129 [(3931,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 2 2 1 3 1),_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 2 3 1)])],
  .comb 4130 [(3902,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub71 = true := by decide +kernel

def _p_Chart1_Step8_sub72 : List BankStep := [
  .comb 4131 [(3919,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4132 [(3933,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4133 [(3934,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 2)])],
  .comb 4134 [(3878,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub72 = true := by decide +kernel

def _p_Chart1_Step8_sub73 : List BankStep := [
  .comb 4135 [(2487,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1),_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4136 [(3913,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 2)])],
  .comb 4137 [(4029,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4138 [(3928,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub73 = true := by decide +kernel

def _p_Chart1_Step8_sub74 : List BankStep := [
  .comb 4139 [(3915,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4140 [(2924,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 _p_Chart1_Step8_m0])],
  .comb 4141 [(3930,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 2)])],
  .comb 4142 [(3932,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub74 = true := by decide +kernel

def _p_Chart1_Step8_sub75 : List BankStep := [
  .comb 4143 [(4082,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 3 1)])],
  .comb 4144 [(3960,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 4145 [(3535,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 1 (_p_Chart1_Step8_m4 0 1 1 1 2 2 3 2)])],
  .comb 4146 [(3299,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 1 (_p_Chart1_Step8_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub75 = true := by decide +kernel

def _p_Chart1_Step8_sub76 : List BankStep := [
  .comb 4147 [(2900,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 2 (_p_Chart1_Step8_m4 0 1 1 2 2 2 3 1)])],
  .comb 4148 [(4087,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 4149 [(4111,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 2 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 4150 [(3922,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub76 = true := by decide +kernel

def _p_Chart1_Step8_sub77 : List BankStep := [
  .comb 4151 [(2968,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 4152 [(2562,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4153 [(3788,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .comb 4154 [(2934,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4107,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub77 = true := by decide +kernel

def _p_Chart1_Step8_sub78 : List BankStep := [
  .comb 4155 [(3615,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1),_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .divGuard 4156 4155 3,
  .comb 4157 [(4100,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 2 3 1)])],
  .comb 4158 [(3609,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub78 = true := by decide +kernel

def _p_Chart1_Step8_sub79 : List BankStep := [
  .comb 4159 [(3610,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 3 1)])],
  .comb 4160 [(3611,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 1 2 1)])],
  .divGuard 4161 4160 3,
  .comb 4162 [(4101,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub79 = true := by decide +kernel

def _p_Chart1_Step8_sub80 : List BankStep := [
  .divGuard 4163 4162 2,
  .comb 4164 [(3603,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4165 [(3617,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 1),_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4166 [(3612,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub80 = true := by decide +kernel

def _p_Chart1_Step8_sub81 : List BankStep := [
  .divGuard 4167 4166 3,
  .comb 4168 [(3338,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .divGuard 4169 4168 3,
  .comb 4170 [(2715,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub81 = true := by decide +kernel

def _p_Chart1_Step8_sub82 : List BankStep := [
  .comb 4171 [(2716,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .divGuard 4172 4171 3,
  .comb 4173 [(3618,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 2 1)])],
  .comb 4174 [(3421,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub82 = true := by decide +kernel

def _p_Chart1_Step8_sub83 : List BankStep := [
  .comb 4175 [(3728,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 4176 [(2699,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4177 [(3606,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .divGuard 4178 4177 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub83 = true := by decide +kernel

def _p_Chart1_Step8_sub84 : List BankStep := [
  .comb 4179 [(3607,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .comb 4180 [(4108,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4181 [(4075,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 1)])],
  .divGuard 4182 4181 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub84 = true := by decide +kernel

def _p_Chart1_Step8_sub85 : List BankStep := [
  .divGuard 4183 4182 3,
  .comb 4184 [(3429,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4185 [(3952,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 4186 [(3742,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub85 = true := by decide +kernel

def _p_Chart1_Step8_sub86 : List BankStep := [
  .divGuard 4187 4186 3,
  .comb 4188 [(4074,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 1)])],
  .divGuard 4189 4188 3,
  .comb 4190 [(3593,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub86 = true := by decide +kernel

def _p_Chart1_Step8_sub87 : List BankStep := [
  .comb 4191 [(3492,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(2709,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 2 2 1 3 1)])],
  .comb 4192 [(3495,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4193 [(3122,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .divGuard 4194 4193 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub87 = true := by decide +kernel

def _p_Chart1_Step8_sub88 : List BankStep := [
  .divGuard 4195 4194 4,
  .divGuard 4196 4195 5,
  .comb 4197 [(3179,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .divGuard 4198 4197 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub88 = true := by decide +kernel

def _p_Chart1_Step8_sub89 : List BankStep := [
  .comb 4199 [(4032,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4200 [(2972,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4201 [(3033,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 2)])],
  .comb 4202 [(3424,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub89 = true := by decide +kernel

def _p_Chart1_Step8_sub90 : List BankStep := [
  .comb 4203 [(3817,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 2 1 3 1)])],
  .comb 4204 [(3680,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 4205 [(3832,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 2 3 1)])],
  .divGuard 4206 4205 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub90 = true := by decide +kernel

def _p_Chart1_Step8_sub91 : List BankStep := [
  .comb 4207 [(3681,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 1 1 1)])],
  .comb 4208 [(3439,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 0 2 2 1)])],
  .comb 4209 [(4009,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4210 [(4025,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub91 = true := by decide +kernel

def _p_Chart1_Step8_sub92 : List BankStep := [
  .divGuard 4211 4210 2,
  .comb 4212 [(3548,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 2 2 1 3 1)])],
  .comb 4213 [(4026,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .divGuard 4214 4213 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub92 = true := by decide +kernel

def _p_Chart1_Step8_sub93 : List BankStep := [
  .divGuard 4215 4214 2,
  .comb 4216 [(3670,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(3131,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 2 2 1)])],
  .comb 4217 [(4198,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 2 3 1)])],
  .comb 4218 [(3180,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub93 = true := by decide +kernel

def _p_Chart1_Step8_sub94 : List BankStep := [
  .divGuard 4219 4218 2,
  .comb 4220 [(3423,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4221 [(4202,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 2 1 1 2 2 3 1)])],
  .comb 4222 [(4203,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub94 = true := by decide +kernel

def _p_Chart1_Step8_sub95 : List BankStep := [
  .comb 4223 [(3786,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 2 1 3 1)])],
  .comb 4224 [(3803,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 3 1)])],
  .comb 4225 [(4206,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 2 1 1 3 1)])],
  .comb 4226 [(3438,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub95 = true := by decide +kernel

def _p_Chart1_Step8_sub96 : List BankStep := [
  .comb 4227 [(4208,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 2 1 1 2 2)])],
  .comb 4228 [(4209,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m2 1 1 2 2),_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 2 1)])],
  .comb 4229 [(3875,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 3 1)])],
  .comb 4230 [(4211,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub96 = true := by decide +kernel

def _p_Chart1_Step8_sub97 : List BankStep := [
  .comb 4231 [(4090,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])],
  .comb 4232 [(3568,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 0 1 1 1 2 2)])],
  .comb 4233 [(4215,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 0 1)])],
  .comb 4234 [(4216,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 0 1 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub97 = true := by decide +kernel

def _p_Chart1_Step8_sub98 : List BankStep := [
  .comb 4235 [(4199,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 2 2 2 3 1)])],
  .comb 4236 [(4047,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m3 1 1 2 1 3 1)])],
  .comb 4237 [(4201,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 2 2 2 3 2)])],
  .comb 4238 [(3241,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub98 = true := by decide +kernel

def _p_Chart1_Step8_sub99 : List BankStep := [
  .comb 4239 [(3567,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m1 1 2)])],
  .comb 4240 [(3494,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tP 1 (_p_Chart1_Step8_m3 1 2 2 1 3 1)])],
  .comb 4241 [(4192,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4242 [(3322,[_p_Chart1_Step8_tP 1 _p_Chart1_Step8_m0]),(4196,[_p_Chart1_Step8_tN 0 (_p_Chart1_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step8_sub99 = true := by decide +kernel

def stepChunk8 : List BankStep := _p_Chart1_Step8_sub0 ++ _p_Chart1_Step8_sub1 ++ _p_Chart1_Step8_sub2 ++ _p_Chart1_Step8_sub3 ++ _p_Chart1_Step8_sub4 ++ _p_Chart1_Step8_sub5 ++ _p_Chart1_Step8_sub6 ++ _p_Chart1_Step8_sub7 ++ _p_Chart1_Step8_sub8 ++ _p_Chart1_Step8_sub9 ++ _p_Chart1_Step8_sub10 ++ _p_Chart1_Step8_sub11 ++ _p_Chart1_Step8_sub12 ++ _p_Chart1_Step8_sub13 ++ _p_Chart1_Step8_sub14 ++ _p_Chart1_Step8_sub15 ++ _p_Chart1_Step8_sub16 ++ _p_Chart1_Step8_sub17 ++ _p_Chart1_Step8_sub18 ++ _p_Chart1_Step8_sub19 ++ _p_Chart1_Step8_sub20 ++ _p_Chart1_Step8_sub21 ++ _p_Chart1_Step8_sub22 ++ _p_Chart1_Step8_sub23 ++ _p_Chart1_Step8_sub24 ++ _p_Chart1_Step8_sub25 ++ _p_Chart1_Step8_sub26 ++ _p_Chart1_Step8_sub27 ++ _p_Chart1_Step8_sub28 ++ _p_Chart1_Step8_sub29 ++ _p_Chart1_Step8_sub30 ++ _p_Chart1_Step8_sub31 ++ _p_Chart1_Step8_sub32 ++ _p_Chart1_Step8_sub33 ++ _p_Chart1_Step8_sub34 ++ _p_Chart1_Step8_sub35 ++ _p_Chart1_Step8_sub36 ++ _p_Chart1_Step8_sub37 ++ _p_Chart1_Step8_sub38 ++ _p_Chart1_Step8_sub39 ++ _p_Chart1_Step8_sub40 ++ _p_Chart1_Step8_sub41 ++ _p_Chart1_Step8_sub42 ++ _p_Chart1_Step8_sub43 ++ _p_Chart1_Step8_sub44 ++ _p_Chart1_Step8_sub45 ++ _p_Chart1_Step8_sub46 ++ _p_Chart1_Step8_sub47 ++ _p_Chart1_Step8_sub48 ++ _p_Chart1_Step8_sub49 ++ _p_Chart1_Step8_sub50 ++ _p_Chart1_Step8_sub51 ++ _p_Chart1_Step8_sub52 ++ _p_Chart1_Step8_sub53 ++ _p_Chart1_Step8_sub54 ++ _p_Chart1_Step8_sub55 ++ _p_Chart1_Step8_sub56 ++ _p_Chart1_Step8_sub57 ++ _p_Chart1_Step8_sub58 ++ _p_Chart1_Step8_sub59 ++ _p_Chart1_Step8_sub60 ++ _p_Chart1_Step8_sub61 ++ _p_Chart1_Step8_sub62 ++ _p_Chart1_Step8_sub63 ++ _p_Chart1_Step8_sub64 ++ _p_Chart1_Step8_sub65 ++ _p_Chart1_Step8_sub66 ++ _p_Chart1_Step8_sub67 ++ _p_Chart1_Step8_sub68 ++ _p_Chart1_Step8_sub69 ++ _p_Chart1_Step8_sub70 ++ _p_Chart1_Step8_sub71 ++ _p_Chart1_Step8_sub72 ++ _p_Chart1_Step8_sub73 ++ _p_Chart1_Step8_sub74 ++ _p_Chart1_Step8_sub75 ++ _p_Chart1_Step8_sub76 ++ _p_Chart1_Step8_sub77 ++ _p_Chart1_Step8_sub78 ++ _p_Chart1_Step8_sub79 ++ _p_Chart1_Step8_sub80 ++ _p_Chart1_Step8_sub81 ++ _p_Chart1_Step8_sub82 ++ _p_Chart1_Step8_sub83 ++ _p_Chart1_Step8_sub84 ++ _p_Chart1_Step8_sub85 ++ _p_Chart1_Step8_sub86 ++ _p_Chart1_Step8_sub87 ++ _p_Chart1_Step8_sub88 ++ _p_Chart1_Step8_sub89 ++ _p_Chart1_Step8_sub90 ++ _p_Chart1_Step8_sub91 ++ _p_Chart1_Step8_sub92 ++ _p_Chart1_Step8_sub93 ++ _p_Chart1_Step8_sub94 ++ _p_Chart1_Step8_sub95 ++ _p_Chart1_Step8_sub96 ++ _p_Chart1_Step8_sub97 ++ _p_Chart1_Step8_sub98 ++ _p_Chart1_Step8_sub99

theorem step8_ok : checkStepChunk bank (deg3Guards 1) stepChunk8 = true := by
  unfold stepChunk8 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
