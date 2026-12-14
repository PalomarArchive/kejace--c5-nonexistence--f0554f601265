module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step6_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step6_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step6_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step6_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step6_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step6_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step6_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step6_sub0 : List BankStep := [
  .comb 3043 [(2289,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3044 [(1631,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 4 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 1)])],
  .comb 3045 [(2145,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3046 [(1391,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 1 1 2 3),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 2 1 2 2 3),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 2 1 1 2 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub0 = true := by decide +kernel

def _p_Chart1_Step6_sub1 : List BankStep := [
  .comb 3047 [(1393,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 4 1 1 2 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 1 2 2 2)])],
  .comb 3048 [(2631,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 3)])],
  .comb 3049 [(1401,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 1)])],
  .comb 3050 [(2634,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub1 = true := by decide +kernel

def _p_Chart1_Step6_sub2 : List BankStep := [
  .comb 3051 [(2635,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 2)])],
  .comb 3052 [(2637,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 2)])],
  .comb 3053 [(1767,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3054 [(1700,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub2 = true := by decide +kernel

def _p_Chart1_Step6_sub3 : List BankStep := [
  .comb 3055 [(2291,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 1)])],
  .comb 3056 [(2428,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2)])],
  .comb 3057 [(2207,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 2 2 2 3 1)])],
  .comb 3058 [(2645,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub3 = true := by decide +kernel

def _p_Chart1_Step6_sub4 : List BankStep := [
  .comb 3059 [(2432,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 3 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 3 3)])],
  .comb 3060 [(2647,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 2)])],
  .comb 3061 [(2648,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 2)])],
  .comb 3062 [(2650,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 4 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub4 = true := by decide +kernel

def _p_Chart1_Step6_sub5 : List BankStep := [
  .comb 3063 [(2651,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 2)])],
  .comb 3064 [(2435,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 4)])],
  .comb 3065 [(2436,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 4)])],
  .comb 3066 [(2437,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub5 = true := by decide +kernel

def _p_Chart1_Step6_sub6 : List BankStep := [
  .comb 3067 [(2653,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 3)])],
  .comb 3068 [(2440,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 3)])],
  .comb 3069 [(2441,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3070 [(2655,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub6 = true := by decide +kernel

def _p_Chart1_Step6_sub7 : List BankStep := [
  .comb 3071 [(2656,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 4 1 1 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 2)])],
  .comb 3072 [(2657,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 2)])],
  .comb 3073 [(2658,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 1)])],
  .comb 3074 [(2659,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub7 = true := by decide +kernel

def _p_Chart1_Step6_sub8 : List BankStep := [
  .comb 3075 [(2442,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 2)])],
  .comb 3076 [(2445,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 2)])],
  .comb 3077 [(2447,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 2 3 2)])],
  .comb 3078 [(2448,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub8 = true := by decide +kernel

def _p_Chart1_Step6_sub9 : List BankStep := [
  .comb 3079 [(2663,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1)])],
  .comb 3080 [(2664,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3081 [(2666,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 2)])],
  .comb 3082 [(2451,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub9 = true := by decide +kernel

def _p_Chart1_Step6_sub10 : List BankStep := [
  .comb 3083 [(2668,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 2 3 3)])],
  .comb 3084 [(2669,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 1 3 3)])],
  .comb 3085 [(2670,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3086 [(2452,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub10 = true := by decide +kernel

def _p_Chart1_Step6_sub11 : List BankStep := [
  .comb 3087 [(2453,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 1 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 2 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3088 [(2454,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 1 3 2)])],
  .comb 3089 [(2674,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 4 1 1 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 2)])],
  .comb 3090 [(2458,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub11 = true := by decide +kernel

def _p_Chart1_Step6_sub12 : List BankStep := [
  .comb 3091 [(2676,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 2 2 3 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 4 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 4)])],
  .comb 3092 [(2677,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 1 2 4 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 4)])],
  .comb 3093 [(2460,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 4)])],
  .comb 3094 [(2461,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub12 = true := by decide +kernel

def _p_Chart1_Step6_sub13 : List BankStep := [
  .comb 3095 [(2679,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 4 1 1 2 3 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 2 2 3 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 1 2 4 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 3)])],
  .comb 3096 [(2463,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 4 1 3 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 4 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 3)])],
  .comb 3097 [(2680,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 4 1 1 2 3 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 2)])],
  .comb 3098 [(2464,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 4 1 3 2 1 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 4 2 1 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub13 = true := by decide +kernel

def _p_Chart1_Step6_sub14 : List BankStep := [
  .comb 3099 [(2681,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 4 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 3 3 3)])],
  .comb 3100 [(2465,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 1 3 4)])],
  .comb 3101 [(2683,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 4 1 1 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 3)])],
  .comb 3102 [(2468,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub14 = true := by decide +kernel

def _p_Chart1_Step6_sub15 : List BankStep := [
  .comb 3103 [(2685,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 4 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 1 2 3 1)])],
  .comb 3104 [(2686,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 2 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step6_tN 3 (_p_Chart1_Step6_m3 0 1 2 4 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 3 3 2)])],
  .comb 3105 [(2469,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 3 3 1),_p_Chart1_Step6_tN 3 (_p_Chart1_Step6_m3 0 1 1 4 3 1),_p_Chart1_Step6_tN 2 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3106 [(2470,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 3 3),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub15 = true := by decide +kernel

def _p_Chart1_Step6_sub16 : List BankStep := [
  .comb 3107 [(2687,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 3 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 2 1 3 2)])],
  .comb 3108 [(2471,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 4 1 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 1 2 3 1)])],
  .comb 3109 [(2688,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(688,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 3 3 3)])],
  .comb 3110 [(708,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub16 = true := by decide +kernel

def _p_Chart1_Step6_sub17 : List BankStep := [
  .comb 3111 [(712,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m1 2 1)])],
  .comb 3112 [(717,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 2 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 1 2 1)])],
  .comb 3113 [(726,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 1 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 1)])],
  .comb 3114 [(759,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub17 = true := by decide +kernel

def _p_Chart1_Step6_sub18 : List BankStep := [
  .comb 3115 [(762,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 3 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1)])],
  .comb 3116 [(1751,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 1)])],
  .comb 3117 [(2287,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 1)])],
  .comb 3118 [(846,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub18 = true := by decide +kernel

def _p_Chart1_Step6_sub19 : List BankStep := [
  .comb 3119 [(849,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 1 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 2 1)])],
  .comb 3120 [(2248,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 1 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m1 1 3)])],
  .comb 3121 [(2313,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 2 1 3 1)])],
  .comb 3122 [(2921,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub19 = true := by decide +kernel

def _p_Chart1_Step6_sub20 : List BankStep := [
  .comb 3123 [(2253,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 1 2)])],
  .comb 3124 [(1772,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3125 [(1642,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3126 [(1889,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub20 = true := by decide +kernel

def _p_Chart1_Step6_sub21 : List BankStep := [
  .comb 3127 [(2711,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 3 1)])],
  .comb 3128 [(2108,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 1)])],
  .comb 3129 [(2109,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 2 1)])],
  .comb 3130 [(2258,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub21 = true := by decide +kernel

def _p_Chart1_Step6_sub22 : List BankStep := [
  .comb 3131 [(2931,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 2 2)])],
  .comb 3132 [(2933,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 2 2 1)])],
  .comb 3133 [(2262,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 1 1 2)])],
  .comb 3134 [(2723,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub22 = true := by decide +kernel

def _p_Chart1_Step6_sub23 : List BankStep := [
  .comb 3135 [(2326,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2)])],
  .comb 3136 [(2080,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3137 [(2938,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3138 [(2329,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub23 = true := by decide +kernel

def _p_Chart1_Step6_sub24 : List BankStep := [
  .comb 3139 [(2941,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3140 [(2729,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])],
  .comb 3141 [(2081,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 2 3 1)])],
  .comb 3142 [(2943,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub24 = true := by decide +kernel

def _p_Chart1_Step6_sub25 : List BankStep := [
  .comb 3143 [(2733,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3144 [(2734,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 1 3 2)])],
  .comb 3145 [(2735,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3146 [(2736,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub25 = true := by decide +kernel

def _p_Chart1_Step6_sub26 : List BankStep := [
  .comb 3147 [(2737,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 1)])],
  .comb 3148 [(2084,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3149 [(2340,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3150 [(2341,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub26 = true := by decide +kernel

def _p_Chart1_Step6_sub27 : List BankStep := [
  .comb 3151 [(2089,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])],
  .comb 3152 [(2342,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])],
  .comb 3153 [(2091,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])],
  .comb 3154 [(2949,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub27 = true := by decide +kernel

def _p_Chart1_Step6_sub28 : List BankStep := [
  .comb 3155 [(2950,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 2 1)])],
  .comb 3156 [(2343,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 2 3 1)])],
  .comb 3157 [(2344,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3158 [(2200,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub28 = true := by decide +kernel

def _p_Chart1_Step6_sub29 : List BankStep := [
  .comb 3159 [(2347,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 2)])],
  .comb 3160 [(2348,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 2)])],
  .comb 3161 [(2749,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])],
  .comb 3162 [(2957,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub29 = true := by decide +kernel

def _p_Chart1_Step6_sub30 : List BankStep := [
  .comb 3163 [(2251,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m1 1 3)])],
  .comb 3164 [(2960,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 2 1)])],
  .comb 3165 [(2353,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])],
  .comb 3166 [(2213,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 2 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub30 = true := by decide +kernel

def _p_Chart1_Step6_sub31 : List BankStep := [
  .comb 3167 [(2963,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 2 1 1 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])],
  .comb 3168 [(2356,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 3)])],
  .comb 3169 [(2967,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 3 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3170 [(2775,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub31 = true := by decide +kernel

def _p_Chart1_Step6_sub32 : List BankStep := [
  .comb 3171 [(2364,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 3 3)])],
  .comb 3172 [(1725,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 3 3 1)])],
  .comb 3173 [(2777,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 3 3 2)])],
  .comb 3174 [(2366,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub32 = true := by decide +kernel

def _p_Chart1_Step6_sub33 : List BankStep := [
  .comb 3175 [(2973,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3176 [(2020,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])],
  .comb 3177 [(1216,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 2 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 2 2 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 1 2 3)])],
  .comb 3178 [(2977,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 3 1 1 2 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 2 1 2 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub33 = true := by decide +kernel

def _p_Chart1_Step6_sub34 : List BankStep := [
  .comb 3179 [(2979,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])],
  .comb 3180 [(2981,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 1)])],
  .comb 3181 [(2787,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1)])],
  .comb 3182 [(2982,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub34 = true := by decide +kernel

def _p_Chart1_Step6_sub35 : List BankStep := [
  .comb 3183 [(2789,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 1)])],
  .comb 3184 [(2790,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3185 [(2374,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2)])],
  .comb 3186 [(2794,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub35 = true := by decide +kernel

def _p_Chart1_Step6_sub36 : List BankStep := [
  .comb 3187 [(2795,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2)])],
  .comb 3188 [(2989,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3189 [(1741,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3190 [(2797,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub36 = true := by decide +kernel

def _p_Chart1_Step6_sub37 : List BankStep := [
  .comb 3191 [(2082,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 3 3 1)])],
  .comb 3192 [(2992,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 1 1 3 1)])],
  .comb 3193 [(2996,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 1)])],
  .comb 3194 [(2800,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub37 = true := by decide +kernel

def _p_Chart1_Step6_sub38 : List BankStep := [
  .comb 3195 [(2383,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 3 3)])],
  .comb 3196 [(2083,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 2 3 3 1)])],
  .comb 3197 [(2997,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 3 3 1)])],
  .comb 3198 [(2803,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub38 = true := by decide +kernel

def _p_Chart1_Step6_sub39 : List BankStep := [
  .comb 3199 [(2804,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m1 3 3)])],
  .comb 3200 [(2805,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 2)])],
  .comb 3201 [(2806,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 2 1 3 2)])],
  .comb 3202 [(2807,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub39 = true := by decide +kernel

def _p_Chart1_Step6_sub40 : List BankStep := [
  .comb 3203 [(2085,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])],
  .comb 3204 [(2386,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 3 2)])],
  .comb 3205 [(2086,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 1 2 3)])],
  .comb 3206 [(3003,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub40 = true := by decide +kernel

def _p_Chart1_Step6_sub41 : List BankStep := [
  .comb 3207 [(2190,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m1 2 3)])],
  .comb 3208 [(2235,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 2 2)])],
  .comb 3209 [(2388,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 1 3 4)])],
  .comb 3210 [(2813,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub41 = true := by decide +kernel

def _p_Chart1_Step6_sub42 : List BankStep := [
  .comb 3211 [(2238,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 3 2 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 4 2 1)])],
  .comb 3212 [(2815,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 3)])],
  .comb 3213 [(2195,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 2 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 2 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 3 2 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 1 1 2 2 3)])],
  .comb 3214 [(2817,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub42 = true := by decide +kernel

def _p_Chart1_Step6_sub43 : List BankStep := [
  .comb 3215 [(3010,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3216 [(2819,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 2)])],
  .comb 3217 [(1300,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 1)])],
  .comb 3218 [(3012,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub43 = true := by decide +kernel

def _p_Chart1_Step6_sub44 : List BankStep := [
  .comb 3219 [(3014,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 4 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 3 2 2 3 1)])],
  .comb 3220 [(2825,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 2)])],
  .comb 3221 [(1688,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3222 [(3015,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub44 = true := by decide +kernel

def _p_Chart1_Step6_sub45 : List BankStep := [
  .comb 3223 [(3016,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 1)])],
  .comb 3224 [(1625,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 4 3 1)])],
  .comb 3225 [(2832,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 3 3 1)])],
  .comb 3226 [(2135,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub45 = true := by decide +kernel

def _p_Chart1_Step6_sub46 : List BankStep := [
  .comb 3227 [(1324,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 3 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 4 2 1)])],
  .comb 3228 [(2398,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3229 [(2401,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 2)])],
  .comb 3230 [(2834,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub46 = true := by decide +kernel

def _p_Chart1_Step6_sub47 : List BankStep := [
  .comb 3231 [(2403,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 4)])],
  .comb 3232 [(2405,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 3)])],
  .comb 3233 [(1346,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 4 2 2 3 1)])],
  .comb 3234 [(3028,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub47 = true := by decide +kernel

def _p_Chart1_Step6_sub48 : List BankStep := [
  .comb 3235 [(2414,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 4)])],
  .comb 3236 [(2415,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3237 [(3041,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 1)])],
  .comb 3238 [(2418,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub48 = true := by decide +kernel

def _p_Chart1_Step6_sub49 : List BankStep := [
  .comb 3239 [(2840,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3240 [(2419,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3241 [(2420,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 3)])],
  .comb 3242 [(2421,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub49 = true := by decide +kernel

def _p_Chart1_Step6_sub50 : List BankStep := [
  .comb 3243 [(2842,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 2)])],
  .comb 3244 [(2422,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2)])],
  .comb 3245 [(2843,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 3 3 2)])],
  .comb 3246 [(3042,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub50 = true := by decide +kernel

def _p_Chart1_Step6_sub51 : List BankStep := [
  .comb 3247 [(3043,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3248 [(1630,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 1)])],
  .comb 3249 [(1392,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 3 2 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 4 2 2)])],
  .comb 3250 [(2848,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub51 = true := by decide +kernel

def _p_Chart1_Step6_sub52 : List BankStep := [
  .comb 3251 [(1400,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 2 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 3 3 1)])],
  .comb 3252 [(3049,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 1)])],
  .comb 3253 [(3053,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 1)])],
  .comb 3254 [(2854,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub52 = true := by decide +kernel

def _p_Chart1_Step6_sub53 : List BankStep := [
  .comb 3255 [(2856,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 3 3 2)])],
  .comb 3256 [(1699,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 3 3 1)])],
  .comb 3257 [(3054,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3258 [(3055,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub53 = true := by decide +kernel

def _p_Chart1_Step6_sub54 : List BankStep := [
  .comb 3259 [(2860,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 3)])],
  .comb 3260 [(2429,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 2 1 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3261 [(2100,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 1 2 2 3 3 1)])],
  .comb 3262 [(2864,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub54 = true := by decide +kernel

def _p_Chart1_Step6_sub55 : List BankStep := [
  .comb 3263 [(2866,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 3 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 3)])],
  .comb 3264 [(3059,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 1 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 3 3)])],
  .comb 3265 [(2868,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3266 [(2869,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub55 = true := by decide +kernel

def _p_Chart1_Step6_sub56 : List BankStep := [
  .comb 3267 [(2871,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 2)])],
  .comb 3268 [(2872,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 2 3 2)])],
  .comb 3269 [(3064,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 4)])],
  .comb 3270 [(3065,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub56 = true := by decide +kernel

def _p_Chart1_Step6_sub57 : List BankStep := [
  .comb 3271 [(3066,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 4)])],
  .comb 3272 [(2875,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3273 [(3068,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 2)])],
  .comb 3274 [(3069,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub57 = true := by decide +kernel

def _p_Chart1_Step6_sub58 : List BankStep := [
  .comb 3275 [(2876,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 2)])],
  .comb 3276 [(2877,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 2 3 1)])],
  .comb 3277 [(2878,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3)])],
  .comb 3278 [(2879,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 3 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 3 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub58 = true := by decide +kernel

def _p_Chart1_Step6_sub59 : List BankStep := [
  .comb 3279 [(3075,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 3)])],
  .comb 3280 [(2880,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3281 [(2882,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3282 [(3076,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub59 = true := by decide +kernel

def _p_Chart1_Step6_sub60 : List BankStep := [
  .comb 3283 [(2884,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 3 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 3)])],
  .comb 3284 [(3077,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 2)])],
  .comb 3285 [(3078,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3286 [(2886,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub60 = true := by decide +kernel

def _p_Chart1_Step6_sub61 : List BankStep := [
  .comb 3287 [(2889,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 2)])],
  .comb 3288 [(3082,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3289 [(2890,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 2 3 1)])],
  .comb 3290 [(2891,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub61 = true := by decide +kernel

def _p_Chart1_Step6_sub62 : List BankStep := [
  .comb 3291 [(2892,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 1 2 2 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 3)])],
  .comb 3292 [(3086,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 3 3)])],
  .comb 3293 [(3087,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3294 [(3088,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 3 1 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub62 = true := by decide +kernel

def _p_Chart1_Step6_sub63 : List BankStep := [
  .comb 3295 [(2895,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 2)])],
  .comb 3296 [(2897,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 3 3 2)])],
  .comb 3297 [(3090,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 4)])],
  .comb 3298 [(3093,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub63 = true := by decide +kernel

def _p_Chart1_Step6_sub64 : List BankStep := [
  .comb 3299 [(3094,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 4)])],
  .comb 3300 [(2899,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 3 2 3 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 4 2 3 3 2),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 4 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 3 3 3)])],
  .comb 3301 [(3096,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 4 1 3 2 1 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 3 1 4 2 1 3 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 3 1 3 2 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 3)])],
  .comb 3302 [(2901,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub64 = true := by decide +kernel

def _p_Chart1_Step6_sub65 : List BankStep := [
  .comb 3303 [(3098,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 4 1 3 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 3 1 4 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 3 1 3 2 1 3 2)])],
  .comb 3304 [(2902,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 3 3 3),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 3 3 3),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m4 0 1 1 2 2 2 3 4)])],
  .comb 3305 [(3100,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 3 1 1 2 1 3 4),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 4)])],
  .comb 3306 [(2904,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub65 = true := by decide +kernel

def _p_Chart1_Step6_sub66 : List BankStep := [
  .comb 3307 [(3102,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 3),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 1 3 4)])],
  .comb 3308 [(3105,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 4 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3309 [(2906,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 2 3 3 3),_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m2 2 2 3 4)])],
  .comb 3310 [(3106,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub66 = true := by decide +kernel

def _p_Chart1_Step6_sub67 : List BankStep := [
  .comb 3311 [(2907,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 1 1 2 4 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 3 3 2)])],
  .comb 3312 [(3108,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(692,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 4 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 1 2 3 1)])],
  .comb 3313 [(696,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 _p_Chart1_Step6_m0])],
  .comb 3314 [(710,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub67 = true := by decide +kernel

def _p_Chart1_Step6_sub68 : List BankStep := [
  .comb 3315 [(713,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 1 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m1 1 1)])],
  .comb 3316 [(765,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 3 2 1 3 1)])],
  .comb 3317 [(768,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3318 [(1752,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub68 = true := by decide +kernel

def _p_Chart1_Step6_sub69 : List BankStep := [
  .comb 3319 [(2146,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 3 1)])],
  .comb 3320 [(2486,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 2)])],
  .comb 3321 [(2488,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 1 3 1)])],
  .comb 3322 [(2252,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub69 = true := by decide +kernel

def _p_Chart1_Step6_sub70 : List BankStep := [
  .comb 3323 [(3123,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 2 1)])],
  .comb 3324 [(1773,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3325 [(1706,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3326 [(1920,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub70 = true := by decide +kernel

def _p_Chart1_Step6_sub71 : List BankStep := [
  .comb 3327 [(2295,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3328 [(2712,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 1)])],
  .comb 3329 [(2929,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])],
  .comb 3330 [(3128,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub71 = true := by decide +kernel

def _p_Chart1_Step6_sub72 : List BankStep := [
  .comb 3331 [(2110,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 2 1)])],
  .comb 3332 [(2217,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 2 1)])],
  .comb 3333 [(2502,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 2 1 3 2)])],
  .comb 3334 [(2932,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 2 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub72 = true := by decide +kernel

def _p_Chart1_Step6_sub73 : List BankStep := [
  .comb 3335 [(2504,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 2 1 3 2)])],
  .comb 3336 [(2714,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m2 1 3 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 1)])],
  .comb 3337 [(2505,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m2 0 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3338 [(2506,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub73 = true := by decide +kernel

def _p_Chart1_Step6_sub74 : List BankStep := [
  .comb 3339 [(2719,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3340 [(2720,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3341 [(2721,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 3 1)])],
  .comb 3342 [(2722,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub74 = true := by decide +kernel

def _p_Chart1_Step6_sub75 : List BankStep := [
  .comb 3343 [(3133,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 2 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 1)])],
  .comb 3344 [(2512,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 2),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2)])],
  .comb 3345 [(2724,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2)])],
  .comb 3346 [(2514,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub75 = true := by decide +kernel

def _p_Chart1_Step6_sub76 : List BankStep := [
  .comb 3347 [(3136,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3348 [(2937,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3349 [(2518,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 1 3 2)])],
  .comb 3350 [(2940,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub76 = true := by decide +kernel

def _p_Chart1_Step6_sub77 : List BankStep := [
  .comb 3351 [(2730,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])],
  .comb 3352 [(3141,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 2 3 1)])],
  .comb 3353 [(3148,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3354 [(2946,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub77 = true := by decide +kernel

def _p_Chart1_Step6_sub78 : List BankStep := [
  .comb 3355 [(2740,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 1 3 2)])],
  .comb 3356 [(2743,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3357 [(2744,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])],
  .comb 3358 [(2745,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub78 = true := by decide +kernel

def _p_Chart1_Step6_sub79 : List BankStep := [
  .comb 3359 [(2529,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3360 [(3151,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 1)])],
  .comb 3361 [(2530,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 3 1)])],
  .comb 3362 [(3153,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub79 = true := by decide +kernel

def _p_Chart1_Step6_sub80 : List BankStep := [
  .comb 3363 [(2948,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])],
  .comb 3364 [(2951,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 1)])],
  .comb 3365 [(2532,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 3 2)])],
  .comb 3366 [(2746,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub80 = true := by decide +kernel

def _p_Chart1_Step6_sub81 : List BankStep := [
  .comb 3367 [(2533,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 3 2)])],
  .comb 3368 [(2534,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1)])],
  .comb 3369 [(2535,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 2 1 1 3 1)])],
  .comb 3370 [(3158,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub81 = true := by decide +kernel

def _p_Chart1_Step6_sub82 : List BankStep := [
  .comb 3371 [(2750,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 3 2)])],
  .comb 3372 [(2538,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 2 3 2)])],
  .comb 3373 [(2539,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 2)])],
  .comb 3374 [(2751,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub82 = true := by decide +kernel

def _p_Chart1_Step6_sub83 : List BankStep := [
  .comb 3375 [(2752,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 1)])],
  .comb 3376 [(2540,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 1)])],
  .comb 3377 [(2541,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3378 [(2543,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub83 = true := by decide +kernel

def _p_Chart1_Step6_sub84 : List BankStep := [
  .comb 3379 [(2756,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 2 3 2)])],
  .comb 3380 [(2757,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3381 [(2758,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 1)])],
  .comb 3382 [(3163,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 2 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub84 = true := by decide +kernel

def _p_Chart1_Step6_sub85 : List BankStep := [
  .comb 3383 [(2759,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3384 [(2760,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3385 [(2548,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])],
  .comb 3386 [(2761,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub85 = true := by decide +kernel

def _p_Chart1_Step6_sub86 : List BankStep := [
  .comb 3387 [(2762,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3388 [(2553,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])],
  .comb 3389 [(2554,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 2 (_p_Chart1_Step6_m2 0 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 1 3 1)])],
  .comb 3390 [(2768,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub86 = true := by decide +kernel

def _p_Chart1_Step6_sub87 : List BankStep := [
  .comb 3391 [(2769,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2)])],
  .comb 3392 [(2770,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 1),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3393 [(3166,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 2 2)])],
  .comb 3394 [(3172,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub87 = true := by decide +kernel

def _p_Chart1_Step6_sub88 : List BankStep := [
  .comb 3395 [(2778,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 2)])],
  .comb 3396 [(2567,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 3 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 2)])],
  .comb 3397 [(2780,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 2)])],
  .comb 3398 [(2569,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 1 3 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub88 = true := by decide +kernel

def _p_Chart1_Step6_sub89 : List BankStep := [
  .comb 3399 [(2781,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 2 3 1)])],
  .comb 3400 [(2570,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 3 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 2 3 1)])],
  .comb 3401 [(2974,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 3 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 2 3 1)])],
  .comb 3402 [(2782,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub89 = true := by decide +kernel

def _p_Chart1_Step6_sub90 : List BankStep := [
  .comb 3403 [(2571,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 2 3 1)])],
  .comb 3404 [(2975,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 2 3 1)])],
  .comb 3405 [(3176,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])],
  .comb 3406 [(2976,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 3 2 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 2 2),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub90 = true := by decide +kernel

def _p_Chart1_Step6_sub91 : List BankStep := [
  .comb 3407 [(3177,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 1 1 2 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 1 1 2 2 2),_p_Chart1_Step6_tN 1 (_p_Chart1_Step6_m3 0 1 1 1 2 3)])],
  .comb 3408 [(2784,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 1 2 3 1),_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 3 3 1),_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 1 2 2 1 3 1)])],
  .comb 3409 [(2980,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 1)])],
  .comb 3410 [(3181,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub91 = true := by decide +kernel

def _p_Chart1_Step6_sub92 : List BankStep := [
  .comb 3411 [(2983,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3412 [(3183,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 1)])],
  .comb 3413 [(2984,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3414 [(2985,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub92 = true := by decide +kernel

def _p_Chart1_Step6_sub93 : List BankStep := [
  .comb 3415 [(3184,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3416 [(2582,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2)])],
  .comb 3417 [(3186,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3418 [(2796,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub93 = true := by decide +kernel

def _p_Chart1_Step6_sub94 : List BankStep := [
  .comb 3419 [(2988,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3420 [(3189,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3421 [(2798,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 2 3 3)])],
  .comb 3422 [(2585,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub94 = true := by decide +kernel

def _p_Chart1_Step6_sub95 : List BankStep := [
  .comb 3423 [(3191,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 3 3 1)])],
  .comb 3424 [(2991,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 3 3 1)])],
  .comb 3425 [(2587,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 1 2 1 3 3)])],
  .comb 3426 [(2995,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub95 = true := by decide +kernel

def _p_Chart1_Step6_sub96 : List BankStep := [
  .comb 3427 [(2801,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 2 2 3 3)])],
  .comb 3428 [(3196,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 2 3 3 1)])],
  .comb 3429 [(2808,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 3)])],
  .comb 3430 [(2591,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub96 = true := by decide +kernel

def _p_Chart1_Step6_sub97 : List BankStep := [
  .comb 3431 [(3203,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 2 3 1)])],
  .comb 3432 [(3000,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 2 3 1)])],
  .comb 3433 [(2810,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 2 1 3 3)])],
  .comb 3434 [(2811,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub97 = true := by decide +kernel

def _p_Chart1_Step6_sub98 : List BankStep := [
  .comb 3435 [(2812,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m3 1 1 2 1 3 2)])],
  .comb 3436 [(2593,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m3 0 2 2 1 3 2)])],
  .comb 3437 [(2594,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 3 2)])],
  .comb 3438 [(3205,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tP 1 (_p_Chart1_Step6_m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub98 = true := by decide +kernel

def _p_Chart1_Step6_sub99 : List BankStep := [
  .comb 3439 [(3002,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 2 3)])],
  .comb 3440 [(3207,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m1 2 3)])],
  .comb 3441 [(3208,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 1 1 2 2)])],
  .comb 3442 [(3004,[_p_Chart1_Step6_tN 0 _p_Chart1_Step6_m0]),(694,[_p_Chart1_Step6_tN 0 (_p_Chart1_Step6_m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step6_sub99 = true := by decide +kernel

def stepChunk6 : List BankStep := _p_Chart1_Step6_sub0 ++ _p_Chart1_Step6_sub1 ++ _p_Chart1_Step6_sub2 ++ _p_Chart1_Step6_sub3 ++ _p_Chart1_Step6_sub4 ++ _p_Chart1_Step6_sub5 ++ _p_Chart1_Step6_sub6 ++ _p_Chart1_Step6_sub7 ++ _p_Chart1_Step6_sub8 ++ _p_Chart1_Step6_sub9 ++ _p_Chart1_Step6_sub10 ++ _p_Chart1_Step6_sub11 ++ _p_Chart1_Step6_sub12 ++ _p_Chart1_Step6_sub13 ++ _p_Chart1_Step6_sub14 ++ _p_Chart1_Step6_sub15 ++ _p_Chart1_Step6_sub16 ++ _p_Chart1_Step6_sub17 ++ _p_Chart1_Step6_sub18 ++ _p_Chart1_Step6_sub19 ++ _p_Chart1_Step6_sub20 ++ _p_Chart1_Step6_sub21 ++ _p_Chart1_Step6_sub22 ++ _p_Chart1_Step6_sub23 ++ _p_Chart1_Step6_sub24 ++ _p_Chart1_Step6_sub25 ++ _p_Chart1_Step6_sub26 ++ _p_Chart1_Step6_sub27 ++ _p_Chart1_Step6_sub28 ++ _p_Chart1_Step6_sub29 ++ _p_Chart1_Step6_sub30 ++ _p_Chart1_Step6_sub31 ++ _p_Chart1_Step6_sub32 ++ _p_Chart1_Step6_sub33 ++ _p_Chart1_Step6_sub34 ++ _p_Chart1_Step6_sub35 ++ _p_Chart1_Step6_sub36 ++ _p_Chart1_Step6_sub37 ++ _p_Chart1_Step6_sub38 ++ _p_Chart1_Step6_sub39 ++ _p_Chart1_Step6_sub40 ++ _p_Chart1_Step6_sub41 ++ _p_Chart1_Step6_sub42 ++ _p_Chart1_Step6_sub43 ++ _p_Chart1_Step6_sub44 ++ _p_Chart1_Step6_sub45 ++ _p_Chart1_Step6_sub46 ++ _p_Chart1_Step6_sub47 ++ _p_Chart1_Step6_sub48 ++ _p_Chart1_Step6_sub49 ++ _p_Chart1_Step6_sub50 ++ _p_Chart1_Step6_sub51 ++ _p_Chart1_Step6_sub52 ++ _p_Chart1_Step6_sub53 ++ _p_Chart1_Step6_sub54 ++ _p_Chart1_Step6_sub55 ++ _p_Chart1_Step6_sub56 ++ _p_Chart1_Step6_sub57 ++ _p_Chart1_Step6_sub58 ++ _p_Chart1_Step6_sub59 ++ _p_Chart1_Step6_sub60 ++ _p_Chart1_Step6_sub61 ++ _p_Chart1_Step6_sub62 ++ _p_Chart1_Step6_sub63 ++ _p_Chart1_Step6_sub64 ++ _p_Chart1_Step6_sub65 ++ _p_Chart1_Step6_sub66 ++ _p_Chart1_Step6_sub67 ++ _p_Chart1_Step6_sub68 ++ _p_Chart1_Step6_sub69 ++ _p_Chart1_Step6_sub70 ++ _p_Chart1_Step6_sub71 ++ _p_Chart1_Step6_sub72 ++ _p_Chart1_Step6_sub73 ++ _p_Chart1_Step6_sub74 ++ _p_Chart1_Step6_sub75 ++ _p_Chart1_Step6_sub76 ++ _p_Chart1_Step6_sub77 ++ _p_Chart1_Step6_sub78 ++ _p_Chart1_Step6_sub79 ++ _p_Chart1_Step6_sub80 ++ _p_Chart1_Step6_sub81 ++ _p_Chart1_Step6_sub82 ++ _p_Chart1_Step6_sub83 ++ _p_Chart1_Step6_sub84 ++ _p_Chart1_Step6_sub85 ++ _p_Chart1_Step6_sub86 ++ _p_Chart1_Step6_sub87 ++ _p_Chart1_Step6_sub88 ++ _p_Chart1_Step6_sub89 ++ _p_Chart1_Step6_sub90 ++ _p_Chart1_Step6_sub91 ++ _p_Chart1_Step6_sub92 ++ _p_Chart1_Step6_sub93 ++ _p_Chart1_Step6_sub94 ++ _p_Chart1_Step6_sub95 ++ _p_Chart1_Step6_sub96 ++ _p_Chart1_Step6_sub97 ++ _p_Chart1_Step6_sub98 ++ _p_Chart1_Step6_sub99

theorem step6_ok : checkStepChunk bank (deg3Guards 1) stepChunk6 = true := by
  unfold stepChunk6 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
