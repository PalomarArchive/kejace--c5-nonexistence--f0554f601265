module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step8_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step8_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step8_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step8_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step8_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step8_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step8_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step8_sub0 : List BankStep := [
  .comb 3804 [(3516,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2735,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 3805 [(3270,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2735,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 3806 [(2745,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2735,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3807 [(3792,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2735,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub0 = true := by decide +kernel

def _p_Chart0_Step8_sub1 : List BankStep := [
  .comb 3808 [(3148,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2735,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3809 [(3225,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2735,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3810 [(3809,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3806,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0])],
  .comb 3811 [(3629,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub1 = true := by decide +kernel

def _p_Chart0_Step8_sub2 : List BankStep := [
  .comb 3812 [(2604,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3813 [(2413,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3814 [(3381,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 3815 [(3009,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub2 = true := by decide +kernel

def _p_Chart0_Step8_sub3 : List BankStep := [
  .comb 3816 [(3684,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])],
  .comb 3817 [(3700,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 2)])],
  .divGuard 3818 3817 3,
  .comb 3819 [(3379,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2555,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub3 = true := by decide +kernel

def _p_Chart0_Step8_sub4 : List BankStep := [
  .comb 3820 [(3673,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 3821 [(2605,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 3 1)])],
  .comb 3822 [(2749,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .divGuard 3823 3822 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub4 = true := by decide +kernel

def _p_Chart0_Step8_sub5 : List BankStep := [
  .comb 3824 [(2805,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])],
  .comb 3825 [(2598,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 3826 [(2808,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 2 3 1)])],
  .comb 3827 [(3639,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub5 = true := by decide +kernel

def _p_Chart0_Step8_sub6 : List BankStep := [
  .comb 3828 [(3656,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .divGuard 3829 3828 2,
  .divGuard 3830 3829 3,
  .comb 3831 [(3606,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub6 = true := by decide +kernel

def _p_Chart0_Step8_sub7 : List BankStep := [
  .comb 3832 [(3655,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 2)])],
  .divGuard 3833 3832 3,
  .comb 3834 [(3123,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])],
  .comb 3835 [(3371,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2366,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub7 = true := by decide +kernel

def _p_Chart0_Step8_sub8 : List BankStep := [
  .comb 3836 [(2791,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 3837 [(2757,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 3838 [(3470,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3839 [(2384,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub8 = true := by decide +kernel

def _p_Chart0_Step8_sub9 : List BankStep := [
  .comb 3840 [(3560,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3841 [(3826,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3842 [(3651,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 2)])],
  .comb 3843 [(3833,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub9 = true := by decide +kernel

def _p_Chart0_Step8_sub10 : List BankStep := [
  .comb 3844 [(3372,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .divGuard 3845 3844 1,
  .comb 3846 [(3745,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 2 3 1)])],
  .comb 3847 [(3715,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub10 = true := by decide +kernel

def _p_Chart0_Step8_sub11 : List BankStep := [
  .comb 3848 [(3643,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 3849 [(3633,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 3850 [(3755,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 3851 [(3646,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 2 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub11 = true := by decide +kernel

def _p_Chart0_Step8_sub12 : List BankStep := [
  .comb 3852 [(3619,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])],
  .comb 3853 [(3636,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3854 [(3648,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3855 [(3649,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub12 = true := by decide +kernel

def _p_Chart0_Step8_sub13 : List BankStep := [
  .comb 3856 [(3594,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 2 1 3 1)])],
  .comb 3857 [(3630,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 2)])],
  .comb 3858 [(3747,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 3859 [(3644,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub13 = true := by decide +kernel

def _p_Chart0_Step8_sub14 : List BankStep := [
  .comb 3860 [(2363,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0])],
  .comb 3861 [(3632,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3862 [(3647,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 3863 [(3802,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub14 = true := by decide +kernel

def _p_Chart0_Step8_sub15 : List BankStep := [
  .comb 3864 [(3679,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 3865 [(3318,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 2)])],
  .comb 3866 [(3112,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2)])],
  .comb 3867 [(2720,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub15 = true := by decide +kernel

def _p_Chart0_Step8_sub16 : List BankStep := [
  .comb 3868 [(3807,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 3869 [(3834,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 3870 [(3761,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3871 [(3654,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub16 = true := by decide +kernel

def _p_Chart0_Step8_sub17 : List BankStep := [
  .comb 3872 [(2781,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 3873 [(2782,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3874 [(2409,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3875 [(3505,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub17 = true := by decide +kernel

def _p_Chart0_Step8_sub18 : List BankStep := [
  .comb 3876 [(2750,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3877 [(2751,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3878 [(2377,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3830,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3879 [(3373,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub18 = true := by decide +kernel

def _p_Chart0_Step8_sub19 : List BankStep := [
  .divGuard 3880 3879 3,
  .comb 3881 [(3820,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 2 3 1)])],
  .comb 3882 [(3821,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .divGuard 3883 3882 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub19 = true := by decide +kernel

def _p_Chart0_Step8_sub20 : List BankStep := [
  .comb 3884 [(3206,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 3885 [(3825,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3886 [(3445,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 3887 [(2546,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub20 = true := by decide +kernel

def _p_Chart0_Step8_sub21 : List BankStep := [
  .comb 3888 [(3831,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3889 [(3795,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .divGuard 3890 3889 2,
  .divGuard 3891 3890 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub21 = true := by decide +kernel

def _p_Chart0_Step8_sub22 : List BankStep := [
  .comb 3892 [(3213,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])],
  .comb 3893 [(3669,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 3894 [(3460,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 2)])],
  .divGuard 3895 3894 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub22 = true := by decide +kernel

def _p_Chart0_Step8_sub23 : List BankStep := [
  .comb 3896 [(3794,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .divGuard 3897 3896 3,
  .comb 3898 [(3370,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3899 [(3276,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2558,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub23 = true := by decide +kernel

def _p_Chart0_Step8_sub24 : List BankStep := [
  .comb 3900 [(3279,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 3901 [(2991,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .divGuard 3902 3901 2,
  .comb 3903 [(3750,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub24 = true := by decide +kernel

def _p_Chart0_Step8_sub25 : List BankStep := [
  .comb 3904 [(2786,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3905 [(2847,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 3906 [(3534,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 3907 [(3548,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub25 = true := by decide +kernel

def _p_Chart0_Step8_sub26 : List BankStep := [
  .divGuard 3908 3907 2,
  .comb 3909 [(3223,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 2 2 1)])],
  .comb 3910 [(3728,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3911 [(3743,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub26 = true := by decide +kernel

def _p_Chart0_Step8_sub27 : List BankStep := [
  .divGuard 3912 3911 2,
  .comb 3913 [(3331,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 2 1 3 1)])],
  .comb 3914 [(3744,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .divGuard 3915 3914 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub27 = true := by decide +kernel

def _p_Chart0_Step8_sub28 : List BankStep := [
  .divGuard 3916 3915 2,
  .comb 3917 [(3391,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2945,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])],
  .comb 3918 [(3194,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3919 [(3419,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub28 = true := by decide +kernel

def _p_Chart0_Step8_sub29 : List BankStep := [
  .comb 3920 [(3909,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 3921 [(3480,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 3922 [(3912,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 3923 [(3171,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub29 = true := by decide +kernel

def _p_Chart0_Step8_sub30 : List BankStep := [
  .comb 3924 [(2965,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3925 [(3765,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])],
  .comb 3926 [(3781,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 2 3 1)])],
  .comb 3927 [(3731,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub30 = true := by decide +kernel

def _p_Chart0_Step8_sub31 : List BankStep := [
  .comb 3928 [(3797,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 2 2 1)])],
  .comb 3929 [(3397,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3930 [(3624,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 3931 [(3722,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub31 = true := by decide +kernel

def _p_Chart0_Step8_sub32 : List BankStep := [
  .comb 3932 [(3735,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3933 [(3736,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])],
  .comb 3934 [(3723,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 3935 [(3805,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub32 = true := by decide +kernel

def _p_Chart0_Step8_sub33 : List BankStep := [
  .comb 3936 [(3737,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 2 1 1 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])],
  .comb 3937 [(3398,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0])],
  .divGuard 3938 3937 0,
  .comb 3939 [(3719,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub33 = true := by decide +kernel

def _p_Chart0_Step8_sub34 : List BankStep := [
  .comb 3940 [(3800,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])],
  .comb 3941 [(3733,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])],
  .comb 3942 [(3734,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3943 [(3706,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub34 = true := by decide +kernel

def _p_Chart0_Step8_sub35 : List BankStep := [
  .comb 3944 [(3757,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 3 1)])],
  .comb 3945 [(3321,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 2 2 2 3 1)])],
  .comb 3946 [(3322,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 2 1 1 2 2 3 1)])],
  .comb 3947 [(3116,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub35 = true := by decide +kernel

def _p_Chart0_Step8_sub36 : List BankStep := [
  .comb 3948 [(3147,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0])],
  .comb 3949 [(3726,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 3950 [(3738,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 3951 [(3740,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub36 = true := by decide +kernel

def _p_Chart0_Step8_sub37 : List BankStep := [
  .comb 3952 [(3913,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 3953 [(3153,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3954 [(3154,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3955 [(3193,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub37 = true := by decide +kernel

def _p_Chart0_Step8_sub38 : List BankStep := [
  .comb 3956 [(2989,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3916,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 3957 [(2955,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 3958 [(3442,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3959 [(2571,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub38 = true := by decide +kernel

def _p_Chart0_Step8_sub39 : List BankStep := [
  .comb 3960 [(3578,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3961 [(3815,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 3 1)])],
  .comb 3962 [(3818,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 3963 [(3696,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub39 = true := by decide +kernel

def _p_Chart0_Step8_sub40 : List BankStep := [
  .comb 3964 [(3763,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 2 3 1)])],
  .comb 3965 [(3701,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 1 2)])],
  .comb 3966 [(3716,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 2)])],
  .comb 3967 [(3688,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub40 = true := by decide +kernel

def _p_Chart0_Step8_sub41 : List BankStep := [
  .comb 3968 [(3678,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3969 [(3692,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 3970 [(3680,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 3971 [(3774,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub41 = true := by decide +kernel

def _p_Chart0_Step8_sub42 : List BankStep := [
  .comb 3972 [(3693,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 2 2 3 1)])],
  .comb 3973 [(3602,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3974 [(3683,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 3975 [(3697,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub42 = true := by decide +kernel

def _p_Chart0_Step8_sub43 : List BankStep := [
  .comb 3976 [(3698,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 3977 [(3674,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 2)])],
  .comb 3978 [(3766,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 3979 [(3613,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub43 = true := by decide +kernel

def _p_Chart0_Step8_sub44 : List BankStep := [
  .comb 3980 [(3689,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 3981 [(3677,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 3982 [(3691,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3983 [(3942,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub44 = true := by decide +kernel

def _p_Chart0_Step8_sub45 : List BankStep := [
  .comb 3984 [(3635,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 3985 [(3323,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 2)])],
  .comb 3986 [(3118,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2)])],
  .comb 3987 [(2723,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub45 = true := by decide +kernel

def _p_Chart0_Step8_sub46 : List BankStep := [
  .comb 3988 [(3950,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 3989 [(3699,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3990 [(2981,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3991 [(2595,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub46 = true := by decide +kernel

def _p_Chart0_Step8_sub47 : List BankStep := [
  .comb 3992 [(2562,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 3993 [(2948,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 3994 [(2990,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3814,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])],
  .comb 3995 [(3401,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub47 = true := by decide +kernel

def _p_Chart0_Step8_sub48 : List BankStep := [
  .comb 3996 [(3512,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .comb 3997 [(2576,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 3998 [(3892,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 3999 [(3664,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub48 = true := by decide +kernel

def _p_Chart0_Step8_sub49 : List BankStep := [
  .comb 4000 [(3893,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 2 3 1)])],
  .comb 4001 [(3897,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 2)])],
  .comb 4002 [(3791,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 4003 [(3686,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub49 = true := by decide +kernel

def _p_Chart0_Step8_sub50 : List BankStep := [
  .comb 4004 [(3658,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 2)])],
  .comb 4005 [(3780,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 4006 [(3926,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 2)])],
  .comb 4007 [(3783,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub50 = true := by decide +kernel

def _p_Chart0_Step8_sub51 : List BankStep := [
  .comb 4008 [(3784,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 2)])],
  .comb 4009 [(3587,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 4010 [(3174,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 4011 [(3663,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub51 = true := by decide +kernel

def _p_Chart0_Step8_sub52 : List BankStep := [
  .comb 4012 [(3787,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 2 2 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4013 [(3708,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])],
  .comb 4014 [(3788,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 4015 [(3667,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub52 = true := by decide +kernel

def _p_Chart0_Step8_sub53 : List BankStep := [
  .comb 4016 [(3793,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 2 2 1 3 1)])],
  .comb 4017 [(3668,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 2 2 3 1)])],
  .comb 4018 [(3782,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4019 [(3584,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub53 = true := by decide +kernel

def _p_Chart0_Step8_sub54 : List BankStep := [
  .comb 4020 [(3705,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 1)])],
  .comb 4021 [(3660,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4022 [(3661,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 2)])],
  .comb 4023 [(3785,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub54 = true := by decide +kernel

def _p_Chart0_Step8_sub55 : List BankStep := [
  .comb 4024 [(3863,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4025 [(3864,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4026 [(3145,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 4027 [(2556,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub55 = true := by decide +kernel

def _p_Chart0_Step8_sub56 : List BankStep := [
  .comb 4028 [(3325,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2)])],
  .comb 4029 [(3326,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 2)])],
  .comb 4030 [(2725,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 2 3 1)])],
  .comb 4031 [(3682,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub56 = true := by decide +kernel

def _p_Chart0_Step8_sub57 : List BankStep := [
  .comb 4032 [(3868,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 2)])],
  .comb 4033 [(3554,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4034 [(3187,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4035 [(3188,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub57 = true := by decide +kernel

def _p_Chart0_Step8_sub58 : List BankStep := [
  .comb 4036 [(2603,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3891,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 4037 [(2992,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 4038 [(3768,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 4039 [(3347,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub58 = true := by decide +kernel

def _p_Chart0_Step8_sub59 : List BankStep := [
  .comb 4040 [(2985,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 3 1)])],
  .comb 4041 [(2430,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4042 [(3055,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 2 1 3 2)])],
  .comb 4043 [(3762,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub59 = true := by decide +kernel

def _p_Chart0_Step8_sub60 : List BankStep := [
  .comb 4044 [(3842,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .comb 4045 [(3349,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(2736,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 4046 [(3836,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 4047 [(3837,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub60 = true := by decide +kernel

def _p_Chart0_Step8_sub61 : List BankStep := [
  .comb 4048 [(2758,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4049 [(3530,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4050 [(3561,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4051 [(4041,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub61 = true := by decide +kernel

def _p_Chart0_Step8_sub62 : List BankStep := [
  .comb 4052 [(3846,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])],
  .comb 4053 [(3847,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 4054 [(3799,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 4055 [(3849,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub62 = true := by decide +kernel

def _p_Chart0_Step8_sub63 : List BankStep := [
  .comb 4056 [(3754,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0])],
  .comb 4057 [(3346,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0])],
  .divGuard 4058 4057 1,
  .divGuard 4059 4058 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub63 = true := by decide +kernel

def _p_Chart0_Step8_sub64 : List BankStep := [
  .divGuard 4060 4059 3,
  .comb 4061 [(3850,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 4062 [(3851,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 1 2 2 1 3 1)])],
  .comb 4063 [(3622,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub64 = true := by decide +kernel

def _p_Chart0_Step8_sub65 : List BankStep := [
  .comb 4064 [(3758,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 4065 [(3855,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])],
  .comb 4066 [(3609,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])],
  .comb 4067 [(3857,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub65 = true := by decide +kernel

def _p_Chart0_Step8_sub66 : List BankStep := [
  .comb 4068 [(3858,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4069 [(3859,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])],
  .comb 4070 [(2740,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])],
  .divGuard 4071 4070 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub66 = true := by decide +kernel

def _p_Chart0_Step8_sub67 : List BankStep := [
  .comb 4072 [(3752,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4073 [(2704,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1),_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 4074 [(4023,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 4075 [(3771,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub67 = true := by decide +kernel

def _p_Chart0_Step8_sub68 : List BankStep := [
  .comb 4076 [(3865,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 2)])],
  .comb 4077 [(3866,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2)])],
  .comb 4078 [(3867,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 2 2 2 3 1)])],
  .comb 4079 [(3776,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub68 = true := by decide +kernel

def _p_Chart0_Step8_sub69 : List BankStep := [
  .comb 4080 [(4032,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m2 0 1 1 2)])],
  .comb 4081 [(3870,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4082 [(3871,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4083 [(3872,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub69 = true := by decide +kernel

def _p_Chart0_Step8_sub70 : List BankStep := [
  .comb 4084 [(3873,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4085 [(3874,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4086 [(3450,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 4087 [(3876,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub70 = true := by decide +kernel

def _p_Chart0_Step8_sub71 : List BankStep := [
  .divGuard 4088 4087 1,
  .comb 4089 [(3877,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4090 [(3878,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4039,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4091 [(3394,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub71 = true := by decide +kernel

def _p_Chart0_Step8_sub72 : List BankStep := [
  .comb 4092 [(3396,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4093 [(3902,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .comb 4094 [(3903,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])],
  .comb 4095 [(3904,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub72 = true := by decide +kernel

def _p_Chart0_Step8_sub73 : List BankStep := [
  .comb 4096 [(3905,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 4097 [(2618,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])],
  .comb 4098 [(3399,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 3 1)])],
  .comb 4099 [(2621,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub73 = true := by decide +kernel

def _p_Chart0_Step8_sub74 : List BankStep := [
  .comb 4100 [(3778,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4101 [(3389,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(2934,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])],
  .comb 4102 [(3957,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4103 [(2956,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub74 = true := by decide +kernel

def _p_Chart0_Step8_sub75 : List BankStep := [
  .comb 4104 [(3493,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4105 [(3565,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4106 [(4099,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 4107 [(3964,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub75 = true := by decide +kernel

def _p_Chart0_Step8_sub76 : List BankStep := [
  .comb 4108 [(3925,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 1 2)])],
  .comb 4109 [(3966,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 2 2 1)])],
  .comb 4110 [(3392,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .divGuard 4111 4110 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub76 = true := by decide +kernel

def _p_Chart0_Step8_sub77 : List BankStep := [
  .comb 4112 [(3773,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .comb 4113 [(3969,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])],
  .comb 4114 [(3970,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 4115 [(3971,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub77 = true := by decide +kernel

def _p_Chart0_Step8_sub78 : List BankStep := [
  .comb 4116 [(3972,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 1)])],
  .comb 4117 [(3590,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])],
  .comb 4118 [(3777,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 2 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 4119 [(3976,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 2 1 1 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub78 = true := by decide +kernel

def _p_Chart0_Step8_sub79 : List BankStep := [
  .comb 4120 [(3977,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 2)])],
  .comb 4121 [(3978,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4122 [(3979,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])],
  .comb 4123 [(3980,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub79 = true := by decide +kernel

def _p_Chart0_Step8_sub80 : List BankStep := [
  .comb 4124 [(2939,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .divGuard 4125 4124 0,
  .comb 4126 [(3772,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 4127 [(3943,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub80 = true := by decide +kernel

def _p_Chart0_Step8_sub81 : List BankStep := [
  .comb 4128 [(3944,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1)])],
  .comb 4129 [(3985,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 2)])],
  .comb 4130 [(3986,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2)])],
  .comb 4131 [(3987,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub81 = true := by decide +kernel

def _p_Chart0_Step8_sub82 : List BankStep := [
  .comb 4132 [(3989,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4133 [(3990,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4134 [(3991,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4135 [(3427,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub82 = true := by decide +kernel

def _p_Chart0_Step8_sub83 : List BankStep := [
  .comb 4136 [(3488,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 1 1)])],
  .comb 4137 [(3992,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4138 [(3993,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 4139 [(3994,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(4091,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 2 1 3 1),_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub83 = true := by decide +kernel

def _p_Chart0_Step8_sub84 : List BankStep := [
  .comb 4140 [(2684,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 4141 [(2360,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4142 [(3848,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 2)])],
  .comb 4143 [(3195,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub84 = true := by decide +kernel

def _p_Chart0_Step8_sub85 : List BankStep := [
  .comb 4144 [(2785,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 4145 [(2852,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 4146 [(3356,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 4147 [(2628,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub85 = true := by decide +kernel

def _p_Chart0_Step8_sub86 : List BankStep := [
  .comb 4148 [(4001,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4149 [(2866,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 2 3 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 1 1 2 1 3 2)])],
  .comb 4150 [(3712,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4151 [(3363,[_p_Chart0_Step8_tP 1 _p_Chart0_Step8_m0]),(3138,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub86 = true := by decide +kernel

def _p_Chart0_Step8_sub87 : List BankStep := [
  .comb 4152 [(3515,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4153 [(3545,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])],
  .comb 4154 [(4147,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4155 [(4005,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub87 = true := by decide +kernel

def _p_Chart0_Step8_sub88 : List BankStep := [
  .comb 4156 [(4006,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 4157 [(3173,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 4158 [(4010,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 4159 [(4011,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub88 = true := by decide +kernel

def _p_Chart0_Step8_sub89 : List BankStep := [
  .comb 4160 [(4012,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])],
  .comb 4161 [(4013,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 2 1 1 3 1)])],
  .comb 4162 [(4014,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])],
  .comb 4163 [(3709,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub89 = true := by decide +kernel

def _p_Chart0_Step8_sub90 : List BankStep := [
  .comb 4164 [(4018,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 1)])],
  .comb 4165 [(4019,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4166 [(4020,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 1)])],
  .comb 4167 [(4021,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub90 = true := by decide +kernel

def _p_Chart0_Step8_sub91 : List BankStep := [
  .comb 4168 [(3599,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m4 0 1 1 1 2 2 3 1)])],
  .comb 4169 [(2703,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 1 2 1),_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 4170 [(3982,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4171 [(3862,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub91 = true := by decide +kernel

def _p_Chart0_Step8_sub92 : List BankStep := [
  .comb 4172 [(4026,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .divGuard 4173 4172 0,
  .comb 4174 [(4028,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 1 1 2 2 1 3 2)])],
  .comb 4175 [(4029,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub92 = true := by decide +kernel

def _p_Chart0_Step8_sub93 : List BankStep := [
  .comb 4176 [(4030,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m4 0 2 1 1 2 2 3 1)])],
  .comb 4177 [(3988,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m2 0 2 2 1)])],
  .comb 4178 [(4034,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4179 [(4035,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub93 = true := by decide +kernel

def _p_Chart0_Step8_sub94 : List BankStep := [
  .comb 4180 [(4036,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(4146,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 1 2 1 3 1)])],
  .comb 4181 [(3197,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 3 1)])],
  .comb 4182 [(3208,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 1 3 1)])],
  .comb 4183 [(4008,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub94 = true := by decide +kernel

def _p_Chart0_Step8_sub95 : List BankStep := [
  .comb 4184 [(3503,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 2 1 3 1)])],
  .comb 4185 [(3520,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m2 1 1 3 1)])],
  .comb 4186 [(3222,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])],
  .comb 4187 [(3910,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub95 = true := by decide +kernel

def _p_Chart0_Step8_sub96 : List BankStep := [
  .comb 4188 [(3810,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 1 1)])],
  .comb 4189 [(3330,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 1 1 2 2 3 1)])],
  .comb 4190 [(3350,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3140,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 4191 [(3918,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 0 1 2 1),_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub96 = true := by decide +kernel

def _p_Chart0_Step8_sub97 : List BankStep := [
  .comb 4192 [(3458,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4193 [(3020,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 0 1)])],
  .comb 4194 [(3481,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m1 3 1)])],
  .comb 4195 [(3923,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub97 = true := by decide +kernel

def _p_Chart0_Step8_sub98 : List BankStep := [
  .comb 4196 [(3796,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 3 1)])],
  .comb 4197 [(3928,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tP 1 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])],
  .comb 4198 [(3804,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 1 1 2 3 1)])],
  .comb 4199 [(3933,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 1 (_p_Chart0_Step8_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub98 = true := by decide +kernel

def _p_Chart0_Step8_sub99 : List BankStep := [
  .comb 4200 [(3934,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 2)])],
  .comb 4201 [(3935,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 1 1 2 2 1)])],
  .comb 4202 [(3936,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tP 2 (_p_Chart0_Step8_m3 0 2 1 1 2 1)])],
  .comb 4203 [(3177,[_p_Chart0_Step8_tN 0 _p_Chart0_Step8_m0]),(3948,[_p_Chart0_Step8_tN 0 (_p_Chart0_Step8_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step8_sub99 = true := by decide +kernel

def stepChunk8 : List BankStep := _p_Chart0_Step8_sub0 ++ _p_Chart0_Step8_sub1 ++ _p_Chart0_Step8_sub2 ++ _p_Chart0_Step8_sub3 ++ _p_Chart0_Step8_sub4 ++ _p_Chart0_Step8_sub5 ++ _p_Chart0_Step8_sub6 ++ _p_Chart0_Step8_sub7 ++ _p_Chart0_Step8_sub8 ++ _p_Chart0_Step8_sub9 ++ _p_Chart0_Step8_sub10 ++ _p_Chart0_Step8_sub11 ++ _p_Chart0_Step8_sub12 ++ _p_Chart0_Step8_sub13 ++ _p_Chart0_Step8_sub14 ++ _p_Chart0_Step8_sub15 ++ _p_Chart0_Step8_sub16 ++ _p_Chart0_Step8_sub17 ++ _p_Chart0_Step8_sub18 ++ _p_Chart0_Step8_sub19 ++ _p_Chart0_Step8_sub20 ++ _p_Chart0_Step8_sub21 ++ _p_Chart0_Step8_sub22 ++ _p_Chart0_Step8_sub23 ++ _p_Chart0_Step8_sub24 ++ _p_Chart0_Step8_sub25 ++ _p_Chart0_Step8_sub26 ++ _p_Chart0_Step8_sub27 ++ _p_Chart0_Step8_sub28 ++ _p_Chart0_Step8_sub29 ++ _p_Chart0_Step8_sub30 ++ _p_Chart0_Step8_sub31 ++ _p_Chart0_Step8_sub32 ++ _p_Chart0_Step8_sub33 ++ _p_Chart0_Step8_sub34 ++ _p_Chart0_Step8_sub35 ++ _p_Chart0_Step8_sub36 ++ _p_Chart0_Step8_sub37 ++ _p_Chart0_Step8_sub38 ++ _p_Chart0_Step8_sub39 ++ _p_Chart0_Step8_sub40 ++ _p_Chart0_Step8_sub41 ++ _p_Chart0_Step8_sub42 ++ _p_Chart0_Step8_sub43 ++ _p_Chart0_Step8_sub44 ++ _p_Chart0_Step8_sub45 ++ _p_Chart0_Step8_sub46 ++ _p_Chart0_Step8_sub47 ++ _p_Chart0_Step8_sub48 ++ _p_Chart0_Step8_sub49 ++ _p_Chart0_Step8_sub50 ++ _p_Chart0_Step8_sub51 ++ _p_Chart0_Step8_sub52 ++ _p_Chart0_Step8_sub53 ++ _p_Chart0_Step8_sub54 ++ _p_Chart0_Step8_sub55 ++ _p_Chart0_Step8_sub56 ++ _p_Chart0_Step8_sub57 ++ _p_Chart0_Step8_sub58 ++ _p_Chart0_Step8_sub59 ++ _p_Chart0_Step8_sub60 ++ _p_Chart0_Step8_sub61 ++ _p_Chart0_Step8_sub62 ++ _p_Chart0_Step8_sub63 ++ _p_Chart0_Step8_sub64 ++ _p_Chart0_Step8_sub65 ++ _p_Chart0_Step8_sub66 ++ _p_Chart0_Step8_sub67 ++ _p_Chart0_Step8_sub68 ++ _p_Chart0_Step8_sub69 ++ _p_Chart0_Step8_sub70 ++ _p_Chart0_Step8_sub71 ++ _p_Chart0_Step8_sub72 ++ _p_Chart0_Step8_sub73 ++ _p_Chart0_Step8_sub74 ++ _p_Chart0_Step8_sub75 ++ _p_Chart0_Step8_sub76 ++ _p_Chart0_Step8_sub77 ++ _p_Chart0_Step8_sub78 ++ _p_Chart0_Step8_sub79 ++ _p_Chart0_Step8_sub80 ++ _p_Chart0_Step8_sub81 ++ _p_Chart0_Step8_sub82 ++ _p_Chart0_Step8_sub83 ++ _p_Chart0_Step8_sub84 ++ _p_Chart0_Step8_sub85 ++ _p_Chart0_Step8_sub86 ++ _p_Chart0_Step8_sub87 ++ _p_Chart0_Step8_sub88 ++ _p_Chart0_Step8_sub89 ++ _p_Chart0_Step8_sub90 ++ _p_Chart0_Step8_sub91 ++ _p_Chart0_Step8_sub92 ++ _p_Chart0_Step8_sub93 ++ _p_Chart0_Step8_sub94 ++ _p_Chart0_Step8_sub95 ++ _p_Chart0_Step8_sub96 ++ _p_Chart0_Step8_sub97 ++ _p_Chart0_Step8_sub98 ++ _p_Chart0_Step8_sub99

theorem step8_ok : checkStepChunk bank (deg3Guards 0) stepChunk8 = true := by
  unfold stepChunk8 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
