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
  .comb 3843 [(3503,[tP 1 m0]),(3316,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3844 [(2728,[tP 1 m0]),(3316,[tN 0 (m1 3 1)])],
  .comb 3845 [(3139,[tP 1 m0]),(3316,[tN 0 (m1 2 1)])],
  .comb 3846 [(3032,[tP 1 m0]),(3316,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 3847 [(3756,[tP 1 m0]),(3316,[tP 1 (m2 0 1 3 1)])],
  .comb 3848 [(3839,[tP 1 m0]),(3833,[tN 0 m0])],
  .comb 3849 [(3142,[tN 0 m0]),(3317,[tN 0 (m1 2 1)])],
  .comb 3850 [(3325,[tN 0 m0]),(3317,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 3851 [(3240,[tN 0 m0]),(3317,[tN 0 (m2 2 1 3 1)])],
  .comb 3852 [(3842,[tN 0 m0]),(3317,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3853 [(3468,[tN 0 m0]),(3317,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3854 [(3244,[tN 0 m0]),(3317,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 3855 [(2855,[tN 0 m0]),(3317,[tP 1 (m2 0 1 3 1)])],
  .comb 3856 [(3197,[tN 0 m0]),(3317,[tP 1 (m1 0 1)])],
  .comb 3857 [(3471,[tN 0 m0]),(3317,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3858 [(3505,[tN 0 m0]),(3317,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 3859 [(3722,[tN 0 m0]),(3317,[tP 1 (m2 1 1 3 1)])],
  .comb 3860 [(3782,[tN 0 m0]),(3317,[tP 1 (m2 1 1 2 1)])],
  .comb 3861 [(2732,[tN 0 m0]),(3317,[tP 1 (m1 3 1)])],
  .comb 3862 [(3856,[tP 1 m0]),(3850,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 3863 [(2823,[tP 1 m0]),(2696,[tP 1 (m2 2 1 3 1)])],
  .comb 3864 [(2824,[tP 1 m0]),(2696,[tN 0 (m2 1 1 3 1)])],
  .comb 3865 [(3222,[tP 1 m0]),(2696,[tN 0 (m2 0 1 2 1)])],
  .comb 3866 [(3457,[tP 1 m0]),(2696,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 3867 [(3509,[tP 1 m0]),(2696,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3868 [(2704,[tP 1 m0]),(2696,[tP 1 (m1 3 1)])],
  .comb 3869 [(3747,[tP 1 m0]),(2696,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3870 [(2916,[tP 1 m0]),(2696,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 3871 [(2927,[tP 1 m0]),(2696,[tP 1 (m1 1 1)])],
  .comb 3872 [(3766,[tP 1 m0]),(2696,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3873 [(2710,[tP 1 m0]),(2696,[tP 1 (m1 0 1)])],
  .comb 3874 [(2700,[tP 1 m0]),(2696,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 3875 [(3150,[tP 1 m0]),(2696,[tP 1 (m1 2 1)])],
  .comb 3876 [(3360,[tP 1 m0]),(2696,[tN 0 (m1 0 1)])],
  .comb 3877 [(3775,[tP 1 m0]),(2696,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3878 [(3793,[tP 1 m0]),(2696,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 3879 [(3219,[tP 1 m0]),(3116,[tP 1 (m2 1 1 2 1)])],
  .comb 3880 [(2605,[tP 1 m0]),(3116,[tP 1 (m2 2 1 3 1)])],
  .comb 3881 [(2827,[tP 1 m0]),(3116,[tP 1 (m2 0 1 3 1)])],
  .comb 3882 [(3456,[tP 1 m0]),(3116,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 3883 [(3518,[tP 1 m0]),(3116,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3884 [(3126,[tP 1 m0]),(3116,[tN 0 (m1 2 1)])],
  .comb 3885 [(3723,[tP 1 m0]),(3116,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3886 [(3825,[tP 1 m0]),(3116,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 3887 [(2483,[tP 1 m0]),(3116,[tN 0 m0])],
  .comb 3888 [(2500,[tP 1 m0]),(3116,[tN 0 (m1 1 1)])],
  .comb 3889 [(2741,[tP 1 m0]),(3116,[tN 0 (m1 3 1)])],
  .comb 3890 [(3667,[tP 1 m0]),(3116,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 3891 [(3810,[tP 1 m0]),(3116,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3892 [(3735,[tP 1 m0]),(3116,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3893 [(3453,[tN 0 m0]),(3318,[tN 0 (m2 0 1 3 1)])],
  .comb 3894 [(3454,[tN 0 m0]),(3318,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 3895 [(2607,[tN 0 m0]),(3318,[tN 0 (m2 1 1 3 1)])],
  .comb 3896 [(3507,[tN 0 m0]),(3318,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3897 [(3463,[tN 0 m0]),(3318,[tN 0 (m2 1 1 2 1)])],
  .comb 3898 [(3326,[tN 0 m0]),(3318,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 3899 [(3846,[tN 0 m0]),(3318,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3900 [(3327,[tN 0 m0]),(3318,[tN 0 (m1 0 1)])],
  .comb 3901 [(2320,[tN 0 m0]),(3318,[tN 0 (m1 3 1)])],
  .comb 3902 [(3695,[tN 0 m0]),(3318,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 3903 [(2323,[tN 0 m0]),(3318,[tP 1 (m1 2 1)])],
  .comb 3904 [(3698,[tN 0 m0]),(3318,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3905 [(2310,[tN 0 m0]),(3318,[tN 0 m0])],
  .comb 3906 [(3851,[tN 0 m0]),(3318,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 3907 [(3147,[tN 0 m0]),(3318,[tP 1 (m1 0 1)])],
  .comb 3908 [(3202,[tN 0 m0]),(3318,[tN 0 (m1 3 1)])],
  .comb 3909 [(3013,[tN 0 m0]),(2306,[tP 1 (m2 1 1 2 1)])],
  .comb 3910 [(3880,[tN 0 m0]),(2306,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 3911 [(3895,[tN 0 m0]),(2306,[tP 1 (m2 0 1 1 1)])],
  .comb 3912 [(2608,[tN 0 m0]),(2306,[tP 1 (m1 0 1)])],
  .comb 3913 [(3270,[tN 0 m0]),(2306,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3914 [(2316,[tN 0 m0]),(2306,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 3915 [(2492,[tN 0 m0]),(2306,[tN 0 (m1 1 1)])],
  .comb 3916 [(3029,[tN 0 m0]),(2306,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3917 [(3726,[tN 0 m0]),(2306,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3918 [(3524,[tN 0 m0]),(2306,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 3919 [(3696,[tN 0 m0]),(2306,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3920 [(2998,[tN 0 m0]),(2306,[tP 1 (m1 3 1)])],
  .comb 3921 [(3307,[tN 0 m0]),(2306,[tN 0 (m2 0 1 3 1)])],
  .comb 3922 [(2964,[tN 0 m0]),(2306,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 3923 [(3920,[tN 0 m0]),(3914,[tP 1 m0])],
  .comb 3924 [(3909,[tN 0 m0]),(2480,[tN 0 (m2 2 1 3 1)])],
  .comb 3925 [(3864,[tN 0 m0]),(2480,[tN 0 (m2 0 1 3 1)])],
  .comb 3926 [(3879,[tN 0 m0]),(2480,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 3927 [(3017,[tN 0 m0]),(2480,[tN 0 (m1 0 1)])],
  .comb 3928 [(3274,[tN 0 m0]),(2480,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3929 [(2494,[tN 0 m0]),(2480,[tN 0 (m1 3 1)])],
  .comb 3930 [(2926,[tN 0 m0]),(2480,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 3931 [(3034,[tN 0 m0]),(2480,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3932 [(3522,[tN 0 m0]),(2480,[tN 0 (m1 0 1)])],
  .comb 3933 [(3787,[tN 0 m0]),(2480,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3934 [(3733,[tN 0 m0]),(2480,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 3935 [(3590,[tN 0 m0]),(2480,[tN 0 (m1 3 1)])],
  .comb 3936 [(3001,[tN 0 m0]),(2480,[tN 0 (m2 1 1 3 1)])],
  .comb 3937 [(3308,[tN 0 m0]),(2480,[tN 0 (m2 0 1 1 1)])],
  .comb 3938 [(3936,[tP 1 m0]),(3929,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 3939 [(3935,[tP 1 m0]),(3929,[tN 0 m0])],
  .comb 3940 [(3881,[tP 1 m0]),(2481,[tP 1 (m2 0 1 2 1)])],
  .comb 3941 [(2829,[tP 1 m0]),(2481,[tP 1 (m1 2 1)])],
  .comb 3942 [(3455,[tP 1 m0]),(2481,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 3943 [(3517,[tP 1 m0]),(2481,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3944 [(3284,[tP 1 m0]),(2481,[tN 0 (m1 2 1)])],
  .comb 3945 [(2496,[tP 1 m0]),(2481,[tP 1 (m1 1 1)])],
  .comb 3946 [(3476,[tP 1 m0]),(2481,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 3947 [(3622,[tP 1 m0]),(2481,[tN 0 (m1 0 1)])],
  .comb 3948 [(3433,[tP 1 m0]),(2481,[tP 1 (m2 2 1 3 1)])],
  .comb 3949 [(3921,[tP 1 m0]),(2481,[tP 1 (m2 2 1 3 1)])],
  .comb 3950 [(3748,[tP 1 m0]),(2481,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 3951 [(3719,[tP 1 m0]),(2481,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3952 [(3948,[tP 1 m0]),(3945,[tN 0 (m1 3 1)])],
  .comb 3953 [(3863,[tN 0 m0]),(2308,[tP 1 (m2 1 1 2 1)])],
  .comb 3954 [(3220,[tN 0 m0]),(2308,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 3955 [(3893,[tN 0 m0]),(2308,[tP 1 (m2 0 1 1 1)])],
  .comb 3956 [(2828,[tN 0 m0]),(2308,[tN 0 (m1 1 1)])],
  .comb 3957 [(3271,[tN 0 m0]),(2308,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3958 [(2318,[tN 0 m0]),(2308,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 3959 [(3753,[tN 0 m0]),(2308,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3960 [(3523,[tN 0 m0]),(2308,[tN 0 (m1 1 1)])],
  .comb 3961 [(3621,[tN 0 m0]),(2308,[tN 0 (m1 0 1)])],
  .comb 3962 [(3238,[tN 0 m0]),(2308,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 3963 [(3199,[tN 0 m0]),(2308,[tN 0 (m1 3 1)])],
  .comb 3964 [(3949,[tN 0 m0]),(2308,[tP 1 (m2 1 1 3 1)])],
  .comb 3965 [(3691,[tN 0 m0]),(2308,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3966 [(3963,[tN 0 m0]),(3958,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 3967 [(3954,[tP 1 m0]),(2697,[tP 1 (m2 2 1 3 1)])],
  .comb 3968 [(3940,[tP 1 m0]),(2697,[tP 1 (m2 1 1 3 1)])],
  .comb 3969 [(3865,[tP 1 m0]),(2697,[tN 0 (m2 1 1 2 1)])],
  .comb 3970 [(3225,[tP 1 m0]),(2697,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 3971 [(3282,[tP 1 m0]),(2697,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3972 [(2705,[tP 1 m0]),(2697,[tP 1 (m1 3 1)])],
  .comb 3973 [(3521,[tP 1 m0]),(2697,[tP 1 (m1 1 1)])],
  .comb 3974 [(3242,[tP 1 m0]),(2697,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 3975 [(3668,[tP 1 m0]),(2697,[tN 0 (m2 0 1 3 1)])],
  .comb 3976 [(3544,[tP 1 m0]),(2697,[tN 0 (m2 0 1 1 1)])],
  .comb 3977 [(3647,[tP 1 m0]),(2697,[tN 0 (m1 2 1)])],
  .comb 3978 [(3826,[tP 1 m0]),(2697,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 3979 [(3767,[tP 1 m0]),(2697,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3980 [(3975,[tP 1 m0]),(3972,[tP 1 (m1 0 1)])],
  .comb 3981 [(3955,[tP 1 m0]),(2698,[tN 0 (m2 2 1 3 1)])],
  .comb 3982 [(3942,[tP 1 m0]),(2698,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 3983 [(3866,[tP 1 m0]),(2698,[tN 0 (m2 1 1 2 1)])],
  .comb 3984 [(3672,[tP 1 m0]),(2698,[tP 1 (m1 2 1)])],
  .comb 3985 [(3510,[tP 1 m0]),(2698,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3986 [(3288,[tP 1 m0]),(2698,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 3987 [(2708,[tP 1 m0]),(2698,[tN 0 (m1 3 1)])],
  .comb 3988 [(3478,[tP 1 m0]),(2698,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3989 [(3770,[tP 1 m0]),(2698,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3990 [(3976,[tP 1 m0]),(2698,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 3991 [(3437,[tP 1 m0]),(2698,[tP 1 (m2 0 1 3 1)])],
  .comb 3992 [(3585,[tP 1 m0]),(2698,[tP 1 (m1 1 1)])],
  .comb 3993 [(3855,[tP 1 m0]),(2698,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3994 [(3991,[tN 0 m0]),(3987,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 3995 [(3926,[tN 0 m0]),(2918,[tN 0 (m2 1 1 3 1)])],
  .comb 3996 [(3969,[tN 0 m0]),(2918,[tN 0 (m2 0 1 3 1)])],
  .comb 3997 [(3223,[tN 0 m0]),(2918,[tN 0 (m1 3 1)])],
  .comb 3998 [(3460,[tN 0 m0]),(2918,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 3999 [(3511,[tN 0 m0]),(2918,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4000 [(2885,[tN 0 m0]),(2918,[tP 1 (m1 3 1)])],
  .comb 4001 [(3806,[tN 0 m0]),(2918,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4002 [(3777,[tN 0 m0]),(2918,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 4003 [(3485,[tN 0 m0]),(2918,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4004 [(2928,[tN 0 m0]),(2918,[tP 1 (m1 1 1)])],
  .comb 4005 [(3118,[tN 0 m0]),(2918,[tN 0 m0])],
  .comb 4006 [(3545,[tN 0 m0]),(2918,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 4007 [(3682,[tN 0 m0]),(2918,[tP 1 (m1 0 1)])],
  .comb 4008 [(3440,[tN 0 m0]),(2918,[tP 1 (m1 2 1)])],
  .comb 4009 [(4008,[tN 0 m0]),(4004,[tP 1 m0])],
  .comb 4010 [(3894,[tP 1 m0]),(3119,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 4011 [(3882,[tP 1 m0]),(3119,[tP 1 (m2 1 1 3 1)])],
  .comb 4012 [(3459,[tP 1 m0]),(3119,[tN 0 (m1 3 1)])],
  .comb 4013 [(3998,[tP 1 m0]),(3119,[tN 0 (m2 1 1 2 1)])],
  .comb 4014 [(3513,[tP 1 m0]),(3119,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 4015 [(2888,[tP 1 m0]),(3119,[tP 1 (m1 3 1)])],
  .comb 4016 [(3854,[tP 1 m0]),(3119,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4017 [(3821,[tP 1 m0]),(3119,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4018 [(3487,[tP 1 m0]),(3119,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 4019 [(3990,[tP 1 m0]),(3119,[tN 0 (m2 0 1 3 1)])],
  .comb 4020 [(3130,[tP 1 m0]),(3119,[tN 0 (m1 2 1)])],
  .comb 4021 [(3332,[tP 1 m0]),(3119,[tN 0 (m1 1 1)])],
  .comb 4022 [(3442,[tP 1 m0]),(3119,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 4023 [(3652,[tP 1 m0]),(3119,[tN 0 (m1 2 1)])],
  .comb 4024 [(3587,[tP 1 m0]),(3119,[tP 1 (m1 1 1)])],
  .comb 4025 [(4022,[tN 0 m0]),(4020,[tN 0 (m1 0 1)])],
  .comb 4026 [(4023,[tN 0 m0]),(4020,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 4027 [(3924,[tP 1 m0]),(2307,[tP 1 (m2 1 1 3 1)])],
  .comb 4028 [(3953,[tP 1 m0]),(2307,[tN 0 (m2 0 1 3 1)])],
  .comb 4029 [(3506,[tP 1 m0]),(2307,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4030 [(3792,[tP 1 m0]),(2307,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 4031 [(3897,[tP 1 m0]),(2307,[tP 1 (m2 0 1 1 1)])],
  .comb 4032 [(3021,[tP 1 m0]),(2307,[tN 0 (m1 0 1)])],
  .comb 4033 [(2317,[tP 1 m0]),(2307,[tP 1 (m1 3 1)])],
  .comb 4034 [(2925,[tP 1 m0]),(2307,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 4035 [(3031,[tP 1 m0]),(2307,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4036 [(3783,[tP 1 m0]),(2307,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4037 [(3525,[tP 1 m0]),(2307,[tN 0 (m1 0 1)])],
  .comb 4038 [(3699,[tP 1 m0]),(2307,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 4039 [(2999,[tP 1 m0]),(2307,[tN 0 (m1 3 1)])],
  .comb 4040 [(4006,[tP 1 m0]),(2307,[tP 1 (m2 0 1 2 1)])],
  .comb 4041 [(4039,[tP 1 m0]),(4033,[tP 1 m0])],
  .comb 4042 [(3967,[tP 1 m0]),(2309,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 4043 [(3910,[tP 1 m0]),(2309,[tN 0 (m2 1 1 3 1)])],
  .comb 4044 [(4010,[tP 1 m0]),(2309,[tN 0 (m2 0 1 1 1)])],
  .comb 4045 [(2874,[tP 1 m0]),(2309,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4046 [(3830,[tP 1 m0]),(2309,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 4047 [(3229,[tP 1 m0]),(2309,[tN 0 (m1 1 1)])],
  .comb 4048 [(2319,[tP 1 m0]),(2309,[tP 1 (m1 3 1)])],
  .comb 4049 [(3814,[tP 1 m0]),(2309,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4050 [(3520,[tP 1 m0]),(2309,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 4051 [(3239,[tP 1 m0]),(2309,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4052 [(3666,[tP 1 m0]),(2309,[tP 1 (m1 0 1)])],
  .comb 4053 [(3201,[tP 1 m0]),(2309,[tN 0 (m1 3 1)])],
  .comb 4054 [(4040,[tP 1 m0]),(2309,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 4055 [(3705,[tP 1 m0]),(2309,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4056 [(4053,[tP 1 m0]),(4048,[tP 1 m0])],
  .comb 4057 [(2772,[tP 1 m0]),(2482,[tP 1 (m1 1 1)])],
  .comb 4058 [(3408,[tP 1 m0]),(2482,[tP 1 (m2 0 1 1 1),tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 4059 [(3911,[tP 1 m0]),(2482,[tN 0 (m2 2 1 3 1)])],
  .comb 4060 [(3982,[tP 1 m0]),(2482,[tP 1 (m2 0 1 3 1)])],
  .comb 4061 [(4011,[tP 1 m0]),(2482,[tP 1 (m2 0 1 2 1)])],
  .comb 4062 [(3508,[tP 1 m0]),(2482,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 4063 [(3859,[tP 1 m0]),(2482,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4064 [(3464,[tP 1 m0]),(2482,[tN 0 (m1 2 1)])],
  .comb 4065 [(3285,[tP 1 m0]),(2482,[tN 0 (m1 2 1)])],
  .comb 4066 [(2498,[tP 1 m0]),(2482,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 4067 [(3477,[tP 1 m0]),(2482,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4068 [(3737,[tP 1 m0]),(2482,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4069 [(3591,[tP 1 m0]),(2482,[tN 0 (m1 3 1)])],
  .comb 4070 [(3435,[tP 1 m0]),(2482,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 4071 [(3582,[tP 1 m0]),(2482,[tN 0 (m1 0 1)])],
  .comb 4072 [(3937,[tP 1 m0]),(2482,[tP 1 (m2 1 1 2 1)])],
  .comb 4073 [(3836,[tP 1 m0]),(2482,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4074 [(4070,[tP 1 m0]),(4066,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 4075 [(4069,[tP 1 m0]),(4066,[tP 1 m0])],
  .comb 4076 [(3983,[tN 0 m0]),(2919,[tN 0 (m2 0 1 3 1)])],
  .comb 4077 [(4013,[tN 0 m0]),(2919,[tN 0 (m2 0 1 2 1)])],
  .comb 4078 [(3860,[tN 0 m0]),(2919,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 4079 [(4031,[tN 0 m0]),(2919,[tP 1 (m2 2 1 3 1)])],
  .comb 4080 [(3512,[tN 0 m0]),(2919,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4081 [(3465,[tN 0 m0]),(2919,[tP 1 (m1 3 1)])],
  .comb 4082 [(2887,[tN 0 m0]),(2919,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 4083 [(3835,[tN 0 m0]),(2919,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4084 [(3799,[tN 0 m0]),(2919,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4085 [(3486,[tN 0 m0]),(2919,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4086 [(2930,[tN 0 m0]),(2919,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 4087 [(4072,[tN 0 m0]),(2919,[tP 1 (m2 1 1 3 1)])],
  .comb 4088 [(3331,[tN 0 m0]),(2919,[tP 1 (m1 0 1)])],
  .comb 4089 [(3441,[tN 0 m0]),(2919,[tP 1 (m1 2 1)])],
  .comb 4090 [(4089,[tP 1 m0]),(4086,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 4091 [(3912,[tP 1 m0]),(2706,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4092 [(2785,[tP 1 m0]),(2706,[tN 0 (m2 1 1 3 1)])],
  .comb 4093 [(2566,[tP 1 m0]),(2706,[tP 1 (m2 1 1 2 1)])],
  .comb 4094 [(3627,[tP 1 m0]),(2706,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 4095 [(3195,[tP 1 m0]),(2706,[tN 0 (m2 0 2 3 1)])],
  .comb 4096 [(3966,[tP 1 m0]),(2706,[tN 0 (m1 3 1)])],
  .comb 4097 [(3980,[tP 1 m0]),(2706,[tN 0 (m1 0 2)])],
  .divGuard 4098 4097 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 4099 [(3624,[tP 1 m0]),(2706,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 4100 [(3956,[tP 1 m0]),(2495,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4101 [(2786,[tP 1 m0]),(2495,[tN 0 (m2 0 1 3 1)])],
  .comb 4102 [(2990,[tP 1 m0]),(2495,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 4103 [(2994,[tP 1 m0]),(2495,[tN 0 (m2 1 2 3 1)])],
  .comb 4104 [(3923,[tP 1 m0]),(2495,[tP 1 (m1 3 1)])],
  .comb 4105 [(3939,[tP 1 m0]),(2495,[tP 1 (m1 1 1)])],
  .divGuard 4106 4105 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .divGuard 4107 4106 3,
  .comb 4108 [(3889,[tP 1 m0]),(2495,[tN 0 (m1 0 1)])],
  .comb 4109 [(3938,[tP 1 m0]),(2495,[tP 1 (m1 1 2)])],
  .divGuard 4110 4109 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 4111 [(3310,[tP 1 m0]),(2495,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 4112 [(3594,[tP 1 m0]),(2495,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4113 [(3608,[tP 1 m0]),(2495,[tP 1 (m2 1 1 2 1)])],
  .comb 4114 [(2978,[tP 1 m0]),(4107,[tN 0 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 4115 [(2939,[tP 1 m0]),(4107,[tP 1 (m1 3 1)])],
  .comb 4116 [(3752,[tP 1 m0]),(4107,[tP 1 (m1 0 1)])],
  .comb 4117 [(2519,[tP 1 m0]),(4107,[tN 0 (m1 1 1)])],
  .comb 4118 [(3844,[tP 1 m0]),(4107,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 4119 [(4103,[tP 1 m0]),(4107,[tN 0 (m2 1 1 3 1)])],
  .comb 4120 [(4110,[tP 1 m0]),(4107,[tN 0 (m2 1 1 2 1)])],
  .comb 4121 [(3595,[tP 1 m0]),(4107,[tP 1 (m1 1 1)])],
  .comb 4122 [(4027,[tP 1 m0]),(4107,[tP 1 (m2 1 1 2 2),tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 4123 [(3995,[tP 1 m0]),(4107,[tN 0 (m2 0 1 2 2)])],
  .comb 4124 [(3927,[tP 1 m0]),(4107,[tN 0 (m2 0 1 2 1)])],
  .comb 4125 [(3604,[tP 1 m0]),(4107,[tP 1 m0])],
  .divGuard 4126 4125 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 4127 [(3916,[tP 1 m0]),(4107,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4128 [(4035,[tP 1 m0]),(4107,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4129 [(3931,[tP 1 m0]),(4107,[tN 0 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4130 [(3902,[tP 1 m0]),(4107,[tN 0 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 4131 [(3919,[tP 1 m0]),(4107,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4132 [(3933,[tP 1 m0]),(4107,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4133 [(3934,[tP 1 m0]),(4107,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4134 [(3878,[tP 1 m0]),(4107,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 4135 [(2487,[tP 1 m0]),(4107,[tP 1 (m1 2 1),tN 0 (m1 3 1)])],
  .comb 4136 [(3913,[tP 1 m0]),(4107,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4137 [(4029,[tP 1 m0]),(4107,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4138 [(3928,[tP 1 m0]),(4107,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 4139 [(3915,[tP 1 m0]),(4107,[tP 1 (m2 1 1 2 1)])],
  .comb 4140 [(2924,[tP 1 m0]),(4107,[tN 0 m0])],
  .comb 4141 [(3930,[tP 1 m0]),(4107,[tP 1 (m1 2 2)])],
  .comb 4142 [(3932,[tP 1 m0]),(4107,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 4143 [(4082,[tP 1 m0]),(4107,[tP 1 (m2 0 1 3 1)])],
  .comb 4144 [(3960,[tP 1 m0]),(4107,[tP 1 (m2 0 1 1 1)])],
  .comb 4145 [(3535,[tP 1 m0]),(4107,[tN 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4146 [(3299,[tP 1 m0]),(4107,[tN 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 4147 [(2900,[tP 1 m0]),(4107,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4148 [(4087,[tP 1 m0]),(4107,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4149 [(4111,[tP 1 m0]),(4107,[tP 2 (m3 0 1 1 1 3 1)])],
  .comb 4150 [(3922,[tP 1 m0]),(4107,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 4151 [(2968,[tP 1 m0]),(4107,[tP 1 (m2 2 1 3 1)])],
  .comb 4152 [(2562,[tP 1 m0]),(4107,[tN 0 (m2 1 1 2 1)])],
  .comb 4153 [(3788,[tP 1 m0]),(4107,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4154 [(2934,[tP 1 m0]),(4107,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 4155 [(3615,[tP 1 m0]),(2709,[tP 1 (m1 1 1),tN 0 (m1 2 1)])],
  .divGuard 4156 4155 3,
  .comb 4157 [(4100,[tP 1 m0]),(2709,[tP 1 (m2 2 2 3 1)])],
  .comb 4158 [(3609,[tP 1 m0]),(2709,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 4159 [(3610,[tP 1 m0]),(2709,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4160 [(3611,[tP 1 m0]),(2709,[tP 1 (m3 0 1 1 1 2 1)])],
  .divGuard 4161 4160 3,
  .comb 4162 [(4101,[tP 1 m0]),(2709,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .divGuard 4163 4162 2,
  .comb 4164 [(3603,[tP 1 m0]),(2709,[tN 0 (m1 1 1)])],
  .comb 4165 [(3617,[tP 1 m0]),(2709,[tP 1 (m1 1 1),tN 0 (m1 2 1)])],
  .comb 4166 [(3612,[tP 1 m0]),(2709,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .divGuard 4167 4166 3,
  .comb 4168 [(3338,[tP 1 m0]),(2709,[tN 0 (m2 0 1 2 1)])],
  .divGuard 4169 4168 3,
  .comb 4170 [(2715,[tP 1 m0]),(2709,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 4171 [(2716,[tP 1 m0]),(2709,[tN 0 (m2 1 1 2 1)])],
  .divGuard 4172 4171 3,
  .comb 4173 [(3618,[tP 1 m0]),(2709,[tN 0 (m2 0 1 2 1)])],
  .comb 4174 [(3421,[tP 1 m0]),(2709,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 4175 [(3728,[tP 1 m0]),(2709,[tP 1 (m2 2 1 3 1)])],
  .comb 4176 [(2699,[tP 1 m0]),(2709,[tP 1 (m1 2 1)])],
  .comb 4177 [(3606,[tP 1 m0]),(2709,[tN 0 (m2 0 1 1 1)])],
  .divGuard 4178 4177 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 4179 [(3607,[tP 1 m0]),(2709,[tP 1 (m2 1 1 2 1)])],
  .comb 4180 [(4108,[tP 1 m0]),(2709,[tN 0 (m1 1 1)])],
  .comb 4181 [(4075,[tP 1 m0]),(2709,[tN 0 (m1 0 1)])],
  .divGuard 4182 4181 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .divGuard 4183 4182 3,
  .comb 4184 [(3429,[tP 1 m0]),(2709,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4185 [(3952,[tP 1 m0]),(2709,[tP 1 (m2 2 1 3 1)])],
  .comb 4186 [(3742,[tP 1 m0]),(2709,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .divGuard 4187 4186 3,
  .comb 4188 [(4074,[tP 1 m0]),(2709,[tP 1 (m2 1 1 2 1)])],
  .divGuard 4189 4188 3,
  .comb 4190 [(3593,[tP 1 m0]),(2709,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 4191 [(3492,[tP 1 m0]),(2709,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 4192 [(3495,[tP 1 m0]),(3131,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4193 [(3122,[tP 1 m0]),(3131,[tN 0 (m1 1 1)])],
  .divGuard 4194 4193 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .divGuard 4195 4194 4,
  .divGuard 4196 4195 5,
  .comb 4197 [(3179,[tP 1 m0]),(3131,[tN 0 (m2 1 1 3 1)])],
  .divGuard 4198 4197 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 4199 [(4032,[tP 1 m0]),(3131,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4200 [(2972,[tP 1 m0]),(3131,[tP 1 (m2 1 1 3 1)])],
  .comb 4201 [(3033,[tP 1 m0]),(3131,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4202 [(3424,[tP 1 m0]),(3131,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 4203 [(3817,[tP 1 m0]),(3131,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4204 [(3680,[tP 1 m0]),(3131,[tN 0 (m2 0 1 1 1)])],
  .comb 4205 [(3832,[tP 1 m0]),(3131,[tN 0 (m2 0 2 3 1)])],
  .divGuard 4206 4205 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 4207 [(3681,[tP 1 m0]),(3131,[tP 1 (m2 0 1 1 1)])],
  .comb 4208 [(3439,[tP 1 m0]),(3131,[tP 1 (m2 0 2 2 1)])],
  .comb 4209 [(4009,[tP 1 m0]),(3131,[tP 1 (m1 2 1)])],
  .comb 4210 [(4025,[tP 1 m0]),(3131,[tN 0 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .divGuard 4211 4210 2,
  .comb 4212 [(3548,[tP 1 m0]),(3131,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 4213 [(4026,[tP 1 m0]),(3131,[tP 1 (m1 0 1)])],
  .divGuard 4214 4213 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .divGuard 4215 4214 2,
  .comb 4216 [(3670,[tP 1 m0]),(3131,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4217 [(4198,[tP 1 m0]),(4196,[tN 0 (m2 1 2 3 1)])],
  .comb 4218 [(3180,[tP 1 m0]),(4196,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .divGuard 4219 4218 2,
  .comb 4220 [(3423,[tP 1 m0]),(4196,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4221 [(4202,[tP 1 m0]),(4196,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4222 [(4203,[tP 1 m0]),(4196,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 4223 [(3786,[tP 1 m0]),(4196,[tN 0 (m2 2 1 3 1)])],
  .comb 4224 [(3803,[tP 1 m0]),(4196,[tP 1 (m2 1 1 3 1)])],
  .comb 4225 [(4206,[tP 1 m0]),(4196,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 4226 [(3438,[tP 1 m0]),(4196,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 4227 [(4208,[tP 1 m0]),(4196,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 4228 [(4209,[tP 1 m0]),(4196,[tP 1 (m2 1 1 2 2),tP 1 (m1 2 1)])],
  .comb 4229 [(3875,[tP 1 m0]),(4196,[tP 1 (m1 3 1)])],
  .comb 4230 [(4211,[tP 1 m0]),(4196,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 4231 [(4090,[tP 1 m0]),(4196,[tN 0 (m1 1 1)])],
  .comb 4232 [(3568,[tP 1 m0]),(4196,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4233 [(4215,[tP 1 m0]),(4196,[tP 1 (m1 0 1)])],
  .comb 4234 [(4216,[tP 1 m0]),(4196,[tP 1 (m3 0 1 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 4235 [(4199,[tP 1 m0]),(4196,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 4236 [(4047,[tP 1 m0]),(4196,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4237 [(4201,[tP 1 m0]),(4196,[tP 1 (m3 1 2 2 2 3 2)])],
  .comb 4238 [(3241,[tP 1 m0]),(4196,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 4239 [(3567,[tP 1 m0]),(4196,[tP 1 (m1 1 2)])],
  .comb 4240 [(3494,[tP 1 m0]),(4196,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 4241 [(4192,[tP 1 m0]),(4196,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4242 [(3322,[tP 1 m0]),(4196,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk8 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step8_ok : checkStepChunk bank (deg3Guards 1) stepChunk8 = true := by
  unfold stepChunk8 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
