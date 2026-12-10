import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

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
  .comb 3804 [(3516,[tN 0 m0]),(2735,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3805 [(3270,[tN 0 m0]),(2735,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3806 [(2745,[tN 0 m0]),(2735,[tN 0 (m1 2 1)])],
  .comb 3807 [(3792,[tN 0 m0]),(2735,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 3808 [(3148,[tN 0 m0]),(2735,[tP 1 (m1 0 1)])],
  .comb 3809 [(3225,[tN 0 m0]),(2735,[tP 1 (m1 2 1)])],
  .comb 3810 [(3809,[tP 1 m0]),(3806,[tP 1 m0])],
  .comb 3811 [(3629,[tP 1 m0]),(2555,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 3812 [(2604,[tP 1 m0]),(2555,[tN 0 (m2 1 1 3 1)])],
  .comb 3813 [(2413,[tP 1 m0]),(2555,[tP 1 (m2 1 1 2 1)])],
  .comb 3814 [(3381,[tP 1 m0]),(2555,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3815 [(3009,[tP 1 m0]),(2555,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 3816 [(3684,[tP 1 m0]),(2555,[tN 0 (m1 3 1)])],
  .comb 3817 [(3700,[tP 1 m0]),(2555,[tP 1 (m1 0 2)])],
  .divGuard 3818 3817 3,
  .comb 3819 [(3379,[tP 1 m0]),(2555,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 3820 [(3673,[tP 1 m0]),(2366,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3821 [(2605,[tP 1 m0]),(2366,[tN 0 (m2 0 1 3 1)])],
  .comb 3822 [(2749,[tP 1 m0]),(2366,[tP 1 (m2 1 1 2 1)])],
  .divGuard 3823 3822 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 3824 [(2805,[tP 1 m0]),(2366,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 3825 [(2598,[tP 1 m0]),(2366,[tN 0 (m2 0 1 2 1)])],
  .comb 3826 [(2808,[tP 1 m0]),(2366,[tN 0 (m2 1 2 3 1)])],
  .comb 3827 [(3639,[tP 1 m0]),(2366,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 3828 [(3656,[tP 1 m0]),(2366,[tP 1 (m1 1 1)])],
  .divGuard 3829 3828 2,
  .divGuard 3830 3829 3,
  .comb 3831 [(3606,[tP 1 m0]),(2366,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 3832 [(3655,[tP 1 m0]),(2366,[tP 1 (m1 1 2)])],
  .divGuard 3833 3832 3,
  .comb 3834 [(3123,[tP 1 m0]),(2366,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 3835 [(3371,[tP 1 m0]),(2366,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 3836 [(2791,[tP 1 m0]),(3830,[tN 0 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 3837 [(2757,[tP 1 m0]),(3830,[tP 1 (m1 3 1)])],
  .comb 3838 [(3470,[tP 1 m0]),(3830,[tP 1 (m1 0 1)])],
  .comb 3839 [(2384,[tP 1 m0]),(3830,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 3840 [(3560,[tP 1 m0]),(3830,[tN 0 (m1 0 1)])],
  .comb 3841 [(3826,[tP 1 m0]),(3830,[tN 0 (m2 1 1 3 1)])],
  .comb 3842 [(3651,[tP 1 m0]),(3830,[tN 0 (m1 2 2)])],
  .comb 3843 [(3833,[tP 1 m0]),(3830,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 3844 [(3372,[tP 1 m0]),(3830,[tN 0 (m1 2 1)])],
  .divGuard 3845 3844 1,
  .comb 3846 [(3745,[tP 1 m0]),(3830,[tP 1 (m2 1 1 2 2),tN 0 (m2 2 2 3 1)])],
  .comb 3847 [(3715,[tP 1 m0]),(3830,[tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 3848 [(3643,[tP 1 m0]),(3830,[tN 0 (m2 0 1 2 1)])],
  .comb 3849 [(3633,[tP 1 m0]),(3830,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 3850 [(3755,[tP 1 m0]),(3830,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 3851 [(3646,[tP 1 m0]),(3830,[tN 0 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 3852 [(3619,[tP 1 m0]),(3830,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 3853 [(3636,[tP 1 m0]),(3830,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3854 [(3648,[tP 1 m0]),(3830,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3855 [(3649,[tP 1 m0]),(3830,[tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 3856 [(3594,[tP 1 m0]),(3830,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 3857 [(3630,[tP 1 m0]),(3830,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3858 [(3747,[tP 1 m0]),(3830,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3859 [(3644,[tP 1 m0]),(3830,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 3860 [(2363,[tP 1 m0]),(3830,[tN 0 m0])],
  .comb 3861 [(3632,[tP 1 m0]),(3830,[tP 1 (m2 1 1 2 1)])],
  .comb 3862 [(3647,[tP 1 m0]),(3830,[tN 0 (m2 0 1 2 1)])],
  .comb 3863 [(3802,[tP 1 m0]),(3830,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 3864 [(3679,[tP 1 m0]),(3830,[tP 1 (m2 0 1 1 1)])],
  .comb 3865 [(3318,[tP 1 m0]),(3830,[tN 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3866 [(3112,[tP 1 m0]),(3830,[tN 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3867 [(2720,[tP 1 m0]),(3830,[tP 2 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 3868 [(3807,[tP 1 m0]),(3830,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3869 [(3834,[tP 1 m0]),(3830,[tP 2 (m3 0 1 1 1 3 1)])],
  .comb 3870 [(3761,[tP 1 m0]),(3830,[tN 0 (m1 1 1)])],
  .comb 3871 [(3654,[tP 1 m0]),(3830,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 3872 [(2781,[tP 1 m0]),(3830,[tP 1 (m2 2 1 3 1)])],
  .comb 3873 [(2782,[tP 1 m0]),(3830,[tP 1 (m2 1 1 3 1)])],
  .comb 3874 [(2409,[tP 1 m0]),(3830,[tN 0 (m2 1 1 2 1)])],
  .comb 3875 [(3505,[tP 1 m0]),(3830,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 3876 [(2750,[tP 1 m0]),(3830,[tN 0 (m1 2 1)])],
  .comb 3877 [(2751,[tP 1 m0]),(3830,[tP 1 (m1 2 1)])],
  .comb 3878 [(2377,[tP 1 m0]),(3830,[tP 1 (m1 2 1)])],
  .comb 3879 [(3373,[tP 1 m0]),(2558,[tP 1 (m1 1 1),tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .divGuard 3880 3879 3,
  .comb 3881 [(3820,[tP 1 m0]),(2558,[tP 1 (m2 2 2 3 1)])],
  .comb 3882 [(3821,[tP 1 m0]),(2558,[tN 0 (m2 1 1 3 1)])],
  .divGuard 3883 3882 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 3884 [(3206,[tP 1 m0]),(2558,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 3885 [(3825,[tP 1 m0]),(2558,[tN 0 (m2 1 1 2 1)])],
  .comb 3886 [(3445,[tP 1 m0]),(2558,[tP 1 (m2 2 1 3 1)])],
  .comb 3887 [(2546,[tP 1 m0]),(2558,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 3888 [(3831,[tP 1 m0]),(2558,[tN 0 (m1 1 1)])],
  .comb 3889 [(3795,[tP 1 m0]),(2558,[tN 0 (m1 0 1)])],
  .divGuard 3890 3889 2,
  .divGuard 3891 3890 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 3892 [(3213,[tP 1 m0]),(2558,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3893 [(3669,[tP 1 m0]),(2558,[tP 1 (m2 2 1 3 1)])],
  .comb 3894 [(3460,[tP 1 m0]),(2558,[tP 1 (m2 1 1 2 2)])],
  .divGuard 3895 3894 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 3896 [(3794,[tP 1 m0]),(2558,[tP 1 (m2 1 1 2 1)])],
  .divGuard 3897 3896 3,
  .comb 3898 [(3370,[tP 1 m0]),(2558,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3899 [(3276,[tP 1 m0]),(2558,[tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 3900 [(3279,[tP 1 m0]),(2945,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3901 [(2991,[tP 1 m0]),(2945,[tN 0 (m2 1 1 3 1)])],
  .divGuard 3902 3901 2,
  .comb 3903 [(3750,[tP 1 m0]),(2945,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 3904 [(2786,[tP 1 m0]),(2945,[tP 1 (m2 1 1 3 1)])],
  .comb 3905 [(2847,[tP 1 m0]),(2945,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 3906 [(3534,[tP 1 m0]),(2945,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3907 [(3548,[tP 1 m0]),(2945,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .divGuard 3908 3907 2,
  .comb 3909 [(3223,[tP 1 m0]),(2945,[tP 1 (m2 0 2 2 1)])],
  .comb 3910 [(3728,[tP 1 m0]),(2945,[tP 1 (m1 2 1)])],
  .comb 3911 [(3743,[tP 1 m0]),(2945,[tN 0 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .divGuard 3912 3911 2,
  .comb 3913 [(3331,[tP 1 m0]),(2945,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 3914 [(3744,[tP 1 m0]),(2945,[tP 1 (m1 0 1)])],
  .divGuard 3915 3914 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .divGuard 3916 3915 2,
  .comb 3917 [(3391,[tP 1 m0]),(2945,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 3918 [(3194,[tP 1 m0]),(3916,[tN 0 (m2 0 1 2 1),tN 0 (m2 1 1 2 1)])],
  .comb 3919 [(3419,[tP 1 m0]),(3916,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 3920 [(3909,[tP 1 m0]),(3916,[tP 1 (m2 0 1 2 1)])],
  .comb 3921 [(3480,[tP 1 m0]),(3916,[tP 1 (m1 3 1)])],
  .comb 3922 [(3912,[tP 1 m0]),(3916,[tP 1 (m2 0 1 1 1)])],
  .comb 3923 [(3171,[tP 1 m0]),(3916,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 3924 [(2965,[tP 1 m0]),(3916,[tN 0 (m1 0 1)])],
  .comb 3925 [(3765,[tP 1 m0]),(3916,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3926 [(3781,[tP 1 m0]),(3916,[tN 0 (m2 1 2 3 1)])],
  .comb 3927 [(3731,[tP 1 m0]),(3916,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 3928 [(3797,[tP 1 m0]),(3916,[tP 1 (m2 0 1 1 2),tN 0 (m2 1 2 2 1)])],
  .comb 3929 [(3397,[tP 1 m0]),(3916,[tN 0 (m1 0 1)])],
  .comb 3930 [(3624,[tP 1 m0]),(3916,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 3931 [(3722,[tP 1 m0]),(3916,[tP 2 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 3932 [(3735,[tP 1 m0]),(3916,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3933 [(3736,[tP 1 m0]),(3916,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 3934 [(3723,[tP 1 m0]),(3916,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3935 [(3805,[tP 1 m0]),(3916,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 3936 [(3737,[tP 1 m0]),(3916,[tP 1 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 3937 [(3398,[tP 1 m0]),(3916,[tP 1 m0])],
  .divGuard 3938 3937 0,
  .comb 3939 [(3719,[tP 1 m0]),(3916,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 3940 [(3800,[tP 1 m0]),(3916,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3941 [(3733,[tP 1 m0]),(3916,[tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3942 [(3734,[tP 1 m0]),(3916,[tN 0 (m2 1 1 3 1)])],
  .comb 3943 [(3706,[tP 1 m0]),(3916,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 3944 [(3757,[tP 1 m0]),(3916,[tN 0 (m2 0 1 3 1)])],
  .comb 3945 [(3321,[tP 1 m0]),(3916,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3946 [(3322,[tP 1 m0]),(3916,[tP 2 (m4 0 2 1 1 2 2 3 1)])],
  .comb 3947 [(3116,[tP 1 m0]),(3916,[tP 2 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 3948 [(3147,[tP 1 m0]),(3916,[tP 1 m0])],
  .comb 3949 [(3726,[tP 1 m0]),(3916,[tP 1 (m2 0 1 1 1)])],
  .comb 3950 [(3738,[tP 1 m0]),(3916,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3951 [(3740,[tP 1 m0]),(3916,[tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 3952 [(3913,[tP 1 m0]),(3916,[tN 1 (m3 0 1 2 1 3 1)])],
  .comb 3953 [(3153,[tP 1 m0]),(3916,[tP 1 (m1 1 1)])],
  .comb 3954 [(3154,[tP 1 m0]),(3916,[tN 0 (m1 1 1)])],
  .comb 3955 [(3193,[tP 1 m0]),(3916,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 3956 [(2989,[tP 1 m0]),(3916,[tP 1 (m2 0 1 1 1)])],
  .comb 3957 [(2955,[tP 1 m0]),(3814,[tP 1 (m1 3 1)])],
  .comb 3958 [(3442,[tP 1 m0]),(3814,[tN 0 (m1 2 1)])],
  .comb 3959 [(2571,[tP 1 m0]),(3814,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 3960 [(3578,[tP 1 m0]),(3814,[tN 0 (m1 0 1)])],
  .comb 3961 [(3815,[tP 1 m0]),(3814,[tN 0 (m2 0 1 3 1)])],
  .comb 3962 [(3818,[tP 1 m0]),(3814,[tN 0 (m2 0 1 2 1)])],
  .comb 3963 [(3696,[tP 1 m0]),(3814,[tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 3964 [(3763,[tP 1 m0]),(3814,[tP 1 (m3 0 1 1 1 2 1),tN 0 (m2 2 2 3 1)])],
  .comb 3965 [(3701,[tP 1 m0]),(3814,[tN 0 (m2 0 1 1 2)])],
  .comb 3966 [(3716,[tP 1 m0]),(3814,[tN 0 (m2 1 1 2 2)])],
  .comb 3967 [(3688,[tP 1 m0]),(3814,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 3968 [(3678,[tP 1 m0]),(3814,[tN 0 (m1 1 1)])],
  .comb 3969 [(3692,[tP 1 m0]),(3814,[tN 0 (m1 2 1)])],
  .comb 3970 [(3680,[tP 1 m0]),(3814,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 3971 [(3774,[tP 1 m0]),(3814,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 3972 [(3693,[tP 1 m0]),(3814,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 3973 [(3602,[tP 1 m0]),(3814,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3974 [(3683,[tP 1 m0]),(3814,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3975 [(3697,[tP 1 m0]),(3814,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 3976 [(3698,[tP 1 m0]),(3814,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 3977 [(3674,[tP 1 m0]),(3814,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3978 [(3766,[tP 1 m0]),(3814,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3979 [(3613,[tP 1 m0]),(3814,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 3980 [(3689,[tP 1 m0]),(3814,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3981 [(3677,[tP 1 m0]),(3814,[tN 0 (m2 0 1 1 1)])],
  .comb 3982 [(3691,[tP 1 m0]),(3814,[tN 0 (m2 1 1 2 1)])],
  .comb 3983 [(3942,[tP 1 m0]),(3814,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 3984 [(3635,[tP 1 m0]),(3814,[tP 1 (m2 0 1 2 1)])],
  .comb 3985 [(3323,[tP 1 m0]),(3814,[tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3986 [(3118,[tP 1 m0]),(3814,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3987 [(2723,[tP 1 m0]),(3814,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 3988 [(3950,[tP 1 m0]),(3814,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3989 [(3699,[tP 1 m0]),(3814,[tP 1 (m1 1 1)])],
  .comb 3990 [(2981,[tP 1 m0]),(3814,[tN 0 (m2 1 1 3 1)])],
  .comb 3991 [(2595,[tP 1 m0]),(3814,[tP 2 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 3992 [(2562,[tP 1 m0]),(3814,[tN 0 (m2 1 1 2 1)])],
  .comb 3993 [(2948,[tP 1 m0]),(3814,[tN 0 (m2 1 1 2 1),tP 1 (m2 1 1 3 1)])],
  .comb 3994 [(2990,[tP 1 m0]),(3814,[tP 1 (m3 0 1 2 1 3 1),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3995 [(3401,[tN 0 m0]),(3891,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 3996 [(3512,[tN 0 m0]),(3891,[tP 1 (m1 1 1)])],
  .comb 3997 [(2576,[tN 0 m0]),(3891,[tN 0 (m1 0 1)])],
  .comb 3998 [(3892,[tN 0 m0]),(3891,[tP 1 (m2 2 1 3 1)])],
  .comb 3999 [(3664,[tN 0 m0]),(3891,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 4000 [(3893,[tN 0 m0]),(3891,[tN 0 (m2 2 2 3 1)])],
  .comb 4001 [(3897,[tN 0 m0]),(3891,[tN 0 (m1 2 2)])],
  .comb 4002 [(3791,[tN 0 m0]),(3891,[tP 1 (m2 0 1 2 1)])],
  .comb 4003 [(3686,[tN 0 m0]),(3891,[tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 4004 [(3658,[tN 0 m0]),(3891,[tN 0 (m1 2 2)])],
  .comb 4005 [(3780,[tN 0 m0]),(3891,[tP 1 (m2 0 1 1 2),tN 0 (m3 0 1 1 1 2 1),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4006 [(3926,[tN 0 m0]),(3891,[tN 0 (m2 0 1 2 2)])],
  .comb 4007 [(3783,[tN 0 m0]),(3891,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 4008 [(3784,[tN 0 m0]),(3891,[tP 1 (m1 2 2)])],
  .comb 4009 [(3587,[tN 0 m0]),(3891,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4010 [(3174,[tN 0 m0]),(3891,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4011 [(3663,[tN 0 m0]),(3891,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 4012 [(3787,[tN 0 m0]),(3891,[tN 0 (m3 0 1 1 2 2 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4013 [(3708,[tN 0 m0]),(3891,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 4014 [(3788,[tN 0 m0]),(3891,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4015 [(3667,[tN 0 m0]),(3891,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 4016 [(3793,[tN 0 m0]),(3891,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4017 [(3668,[tN 0 m0]),(3891,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4018 [(3782,[tN 0 m0]),(3891,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4019 [(3584,[tN 0 m0]),(3891,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 4020 [(3705,[tN 0 m0]),(3891,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4021 [(3660,[tN 0 m0]),(3891,[tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4022 [(3661,[tN 0 m0]),(3891,[tP 1 (m1 2 2)])],
  .comb 4023 [(3785,[tN 0 m0]),(3891,[tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 4024 [(3863,[tN 0 m0]),(3891,[tP 1 (m2 1 1 3 1)])],
  .comb 4025 [(3864,[tN 0 m0]),(3891,[tP 1 (m2 1 1 3 1)])],
  .comb 4026 [(3145,[tN 0 m0]),(3891,[tP 1 (m2 0 1 2 1)])],
  .comb 4027 [(2556,[tN 0 m0]),(3891,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 4028 [(3325,[tN 0 m0]),(3891,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4029 [(3326,[tN 0 m0]),(3891,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4030 [(2725,[tN 0 m0]),(3891,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4031 [(3682,[tN 0 m0]),(3891,[tP 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 4032 [(3868,[tN 0 m0]),(3891,[tP 1 (m2 1 1 2 2)])],
  .comb 4033 [(3554,[tN 0 m0]),(3891,[tP 1 (m1 2 1)])],
  .comb 4034 [(3187,[tN 0 m0]),(3891,[tP 1 (m2 1 1 2 1)])],
  .comb 4035 [(3188,[tN 0 m0]),(3891,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 4036 [(2603,[tN 0 m0]),(3891,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4037 [(2992,[tN 0 m0]),(2736,[tP 1 (m2 0 1 2 1)])],
  .comb 4038 [(3768,[tN 0 m0]),(2736,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4039 [(3347,[tN 0 m0]),(2736,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 4040 [(2985,[tN 0 m0]),(2736,[tN 0 (m2 0 1 3 1)])],
  .comb 4041 [(2430,[tN 0 m0]),(2736,[tN 0 (m2 1 1 2 1)])],
  .comb 4042 [(3055,[tN 0 m0]),(2736,[tP 2 (m3 0 1 2 1 3 2)])],
  .comb 4043 [(3762,[tN 0 m0]),(2736,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 4044 [(3842,[tN 0 m0]),(2736,[tP 1 (m1 1 1)])],
  .comb 4045 [(3349,[tN 0 m0]),(2736,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4046 [(3836,[tP 1 m0]),(4039,[tN 0 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 4047 [(3837,[tP 1 m0]),(4039,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 4048 [(2758,[tP 1 m0]),(4039,[tP 1 (m1 3 1)])],
  .comb 4049 [(3530,[tP 1 m0]),(4039,[tP 1 (m1 0 1)])],
  .comb 4050 [(3561,[tP 1 m0]),(4039,[tN 0 (m1 0 1)])],
  .comb 4051 [(4041,[tP 1 m0]),(4039,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 4052 [(3846,[tP 1 m0]),(4039,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4053 [(3847,[tP 1 m0]),(4039,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4054 [(3799,[tP 1 m0]),(4039,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4055 [(3849,[tP 1 m0]),(4039,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 4056 [(3754,[tP 1 m0]),(4039,[tP 1 m0])],
  .comb 4057 [(3346,[tP 1 m0]),(4039,[tP 1 m0])],
  .divGuard 4058 4057 1,
  .divGuard 4059 4058 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .divGuard 4060 4059 3,
  .comb 4061 [(3850,[tP 1 m0]),(4039,[tP 2 (m3 1 1 2 2 3 1)])],
  .comb 4062 [(3851,[tP 1 m0]),(4039,[tN 1 (m3 1 2 2 1 3 1)])],
  .comb 4063 [(3622,[tP 1 m0]),(4039,[tN 0 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 4064 [(3758,[tP 1 m0]),(4039,[tP 2 (m3 0 1 1 1 2 2)])],
  .comb 4065 [(3855,[tP 1 m0]),(4039,[tN 1 (m3 0 1 1 2 2 1)])],
  .comb 4066 [(3609,[tP 1 m0]),(4039,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4067 [(3857,[tP 1 m0]),(4039,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 4068 [(3858,[tP 1 m0]),(4039,[tP 2 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4069 [(3859,[tP 1 m0]),(4039,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4070 [(2740,[tP 1 m0]),(4039,[tN 0 (m1 3 1)])],
  .divGuard 4071 4070 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 4072 [(3752,[tP 1 m0]),(4039,[tP 1 (m2 1 1 2 1)])],
  .comb 4073 [(2704,[tP 1 m0]),(4039,[tN 1 (m3 0 1 1 1 2 1),tP 2 (m3 0 1 1 1 3 1)])],
  .comb 4074 [(4023,[tP 1 m0]),(4039,[tP 1 (m2 0 1 2 1)])],
  .comb 4075 [(3771,[tP 1 m0]),(4039,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 4076 [(3865,[tP 1 m0]),(4039,[tN 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4077 [(3866,[tP 1 m0]),(4039,[tN 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4078 [(3867,[tP 1 m0]),(4039,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4079 [(3776,[tP 1 m0]),(4039,[tP 2 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 4080 [(4032,[tP 1 m0]),(4039,[tP 2 (m2 0 1 1 2)])],
  .comb 4081 [(3870,[tP 1 m0]),(4039,[tN 0 (m1 1 1),tN 0 (m1 2 1)])],
  .comb 4082 [(3871,[tP 1 m0]),(4039,[tP 1 (m1 2 1)])],
  .comb 4083 [(3872,[tP 1 m0]),(4039,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 4084 [(3873,[tP 1 m0]),(4039,[tP 1 (m2 1 1 3 1)])],
  .comb 4085 [(3874,[tP 1 m0]),(4039,[tN 0 (m2 1 1 2 1)])],
  .comb 4086 [(3450,[tP 1 m0]),(4039,[tP 1 (m2 0 1 1 1)])],
  .comb 4087 [(3876,[tP 1 m0]),(4039,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .divGuard 4088 4087 1,
  .comb 4089 [(3877,[tP 1 m0]),(4039,[tP 1 (m1 3 1)])],
  .comb 4090 [(3878,[tP 1 m0]),(4039,[tP 1 (m1 3 1)])],
  .comb 4091 [(3394,[tP 1 m0]),(2934,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 4092 [(3396,[tP 1 m0]),(2934,[tP 1 (m1 0 1)])],
  .comb 4093 [(3902,[tP 1 m0]),(2934,[tN 0 (m1 1 1)])],
  .comb 4094 [(3903,[tP 1 m0]),(2934,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4095 [(3904,[tP 1 m0]),(2934,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 4096 [(3905,[tP 1 m0]),(2934,[tP 2 (m3 1 1 2 1 3 2)])],
  .comb 4097 [(2618,[tP 1 m0]),(2934,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4098 [(3399,[tP 1 m0]),(2934,[tP 1 (m2 0 1 3 1)])],
  .comb 4099 [(2621,[tP 1 m0]),(2934,[tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 4100 [(3778,[tP 1 m0]),(2934,[tN 0 (m1 3 1)])],
  .comb 4101 [(3389,[tP 1 m0]),(2934,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 4102 [(3957,[tP 1 m0]),(4091,[tP 1 (m1 3 1)])],
  .comb 4103 [(2956,[tP 1 m0]),(4091,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 4104 [(3493,[tP 1 m0]),(4091,[tP 1 (m1 2 1)])],
  .comb 4105 [(3565,[tP 1 m0]),(4091,[tP 1 (m1 0 1)])],
  .comb 4106 [(4099,[tP 1 m0]),(4091,[tP 1 (m2 0 1 1 1)])],
  .comb 4107 [(3964,[tP 1 m0]),(4091,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 4108 [(3925,[tP 1 m0]),(4091,[tN 0 (m2 0 1 1 2)])],
  .comb 4109 [(3966,[tP 1 m0]),(4091,[tP 1 (m2 1 2 2 1)])],
  .comb 4110 [(3392,[tP 1 m0]),(4091,[tN 0 (m1 1 1)])],
  .divGuard 4111 4110 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 4112 [(3773,[tP 1 m0]),(4091,[tP 1 (m1 1 1)])],
  .comb 4113 [(3969,[tP 1 m0]),(4091,[tP 1 (m1 1 1)])],
  .comb 4114 [(3970,[tP 1 m0]),(4091,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4115 [(3971,[tP 1 m0]),(4091,[tP 2 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 4116 [(3972,[tP 1 m0]),(4091,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4117 [(3590,[tP 1 m0]),(4091,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4118 [(3777,[tP 1 m0]),(4091,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4119 [(3976,[tP 1 m0]),(4091,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 4120 [(3977,[tP 1 m0]),(4091,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4121 [(3978,[tP 1 m0]),(4091,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4122 [(3979,[tP 1 m0]),(4091,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4123 [(3980,[tP 1 m0]),(4091,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 4124 [(2939,[tP 1 m0]),(4091,[tP 1 (m1 2 1)])],
  .divGuard 4125 4124 0,
  .comb 4126 [(3772,[tP 1 m0]),(4091,[tP 1 (m2 0 1 1 1)])],
  .comb 4127 [(3943,[tP 1 m0]),(4091,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 4128 [(3944,[tP 1 m0]),(4091,[tN 0 (m2 0 1 2 1)])],
  .comb 4129 [(3985,[tP 1 m0]),(4091,[tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4130 [(3986,[tP 1 m0]),(4091,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4131 [(3987,[tP 1 m0]),(4091,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 4132 [(3989,[tP 1 m0]),(4091,[tP 1 (m1 2 1)])],
  .comb 4133 [(3990,[tP 1 m0]),(4091,[tN 0 (m2 1 1 3 1)])],
  .comb 4134 [(3991,[tP 1 m0]),(4091,[tP 2 (m2 1 1 2 1)])],
  .comb 4135 [(3427,[tP 1 m0]),(4091,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 4136 [(3488,[tP 1 m0]),(4091,[tN 0 (m2 0 1 1 1)])],
  .comb 4137 [(3992,[tP 1 m0]),(4091,[tN 0 (m2 1 1 3 1)])],
  .comb 4138 [(3993,[tP 1 m0]),(4091,[tN 0 (m2 1 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 4139 [(3994,[tP 1 m0]),(4091,[tP 1 (m3 0 1 2 1 3 1),tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 4140 [(2684,[tP 1 m0]),(3138,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4141 [(2360,[tP 1 m0]),(3138,[tP 1 (m1 0 1)])],
  .comb 4142 [(3848,[tP 1 m0]),(3138,[tP 1 (m2 1 1 2 2)])],
  .comb 4143 [(3195,[tP 1 m0]),(3138,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 4144 [(2785,[tP 1 m0]),(3138,[tN 0 (m2 2 1 3 1)])],
  .comb 4145 [(2852,[tP 1 m0]),(3138,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4146 [(3356,[tP 1 m0]),(3138,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4147 [(2628,[tP 1 m0]),(3138,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 4148 [(4001,[tP 1 m0]),(3138,[tN 0 (m1 2 1)])],
  .comb 4149 [(2866,[tP 1 m0]),(3138,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4150 [(3712,[tP 1 m0]),(3138,[tP 1 (m1 0 1)])],
  .comb 4151 [(3363,[tP 1 m0]),(3138,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 4152 [(3515,[tN 0 m0]),(4146,[tN 0 (m1 2 1)])],
  .comb 4153 [(3545,[tN 0 m0]),(4146,[tP 1 (m1 2 1)])],
  .comb 4154 [(4147,[tN 0 m0]),(4146,[tN 0 (m1 0 1)])],
  .comb 4155 [(4005,[tN 0 m0]),(4146,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 4156 [(4006,[tN 0 m0]),(4146,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4157 [(3173,[tN 0 m0]),(4146,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4158 [(4010,[tN 0 m0]),(4146,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4159 [(4011,[tN 0 m0]),(4146,[tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 4160 [(4012,[tN 0 m0]),(4146,[tP 2 (m3 0 1 1 2 3 1)])],
  .comb 4161 [(4013,[tN 0 m0]),(4146,[tP 2 (m3 0 2 1 1 3 1)])],
  .comb 4162 [(4014,[tN 0 m0]),(4146,[tP 2 (m3 0 1 1 2 2 1)])],
  .comb 4163 [(3709,[tN 0 m0]),(4146,[tN 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 4164 [(4018,[tN 0 m0]),(4146,[tP 2 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4165 [(4019,[tN 0 m0]),(4146,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4166 [(4020,[tN 0 m0]),(4146,[tP 2 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4167 [(4021,[tN 0 m0]),(4146,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 4168 [(3599,[tN 0 m0]),(4146,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4169 [(2703,[tN 0 m0]),(4146,[tP 2 (m3 0 1 1 1 2 1),tN 1 (m3 0 1 1 1 3 1)])],
  .comb 4170 [(3982,[tN 0 m0]),(4146,[tP 1 (m2 1 1 2 1)])],
  .comb 4171 [(3862,[tN 0 m0]),(4146,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 4172 [(4026,[tN 0 m0]),(4146,[tN 0 (m2 1 1 3 1)])],
  .divGuard 4173 4172 0,
  .comb 4174 [(4028,[tN 0 m0]),(4146,[tN 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4175 [(4029,[tN 0 m0]),(4146,[tN 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 4176 [(4030,[tN 0 m0]),(4146,[tP 2 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4177 [(3988,[tN 0 m0]),(4146,[tN 1 (m2 0 2 2 1)])],
  .comb 4178 [(4034,[tN 0 m0]),(4146,[tN 0 (m2 1 1 3 1)])],
  .comb 4179 [(4035,[tN 0 m0]),(4146,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 4180 [(4036,[tN 0 m0]),(4146,[tN 1 (m3 0 1 2 1 3 1)])],
  .comb 4181 [(3197,[tN 0 m0]),(3140,[tN 0 (m2 0 1 3 1)])],
  .comb 4182 [(3208,[tN 0 m0]),(3140,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4183 [(4008,[tN 0 m0]),(3140,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 4184 [(3503,[tN 0 m0]),(3140,[tN 0 (m2 2 1 3 1)])],
  .comb 4185 [(3520,[tN 0 m0]),(3140,[tP 1 (m2 1 1 3 1)])],
  .comb 4186 [(3222,[tN 0 m0]),(3140,[tN 0 (m2 1 1 2 1)])],
  .comb 4187 [(3910,[tN 0 m0]),(3140,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 4188 [(3810,[tN 0 m0]),(3140,[tN 0 (m1 1 1)])],
  .comb 4189 [(3330,[tN 0 m0]),(3140,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4190 [(3350,[tN 0 m0]),(3140,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4191 [(3918,[tN 0 m0]),(3948,[tN 0 (m2 0 1 2 1),tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 4192 [(3458,[tN 0 m0]),(3948,[tN 0 (m1 3 1)])],
  .comb 4193 [(3020,[tN 0 m0]),(3948,[tP 1 (m1 0 1)])],
  .comb 4194 [(3481,[tN 0 m0]),(3948,[tN 0 (m1 3 1)])],
  .comb 4195 [(3923,[tN 0 m0]),(3948,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 4196 [(3796,[tN 0 m0]),(3948,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4197 [(3928,[tN 0 m0]),(3948,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4198 [(3804,[tN 0 m0]),(3948,[tN 1 (m3 0 1 1 2 3 1)])],
  .comb 4199 [(3933,[tN 0 m0]),(3948,[tN 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 4200 [(3934,[tN 0 m0]),(3948,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4201 [(3935,[tN 0 m0]),(3948,[tP 2 (m3 0 1 1 2 2 1)])],
  .comb 4202 [(3936,[tN 0 m0]),(3948,[tP 2 (m3 0 2 1 1 2 1)])],
  .comb 4203 [(3177,[tN 0 m0]),(3948,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk8 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step8_ok : checkStepChunk bank (deg3Guards 0) stepChunk8 = true := by
  unfold stepChunk8 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
