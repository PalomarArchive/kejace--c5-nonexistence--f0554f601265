module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step6_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step6_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step6_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step6_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step6_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step6_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step6_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step6_sub0 : List BankStep := [
  .comb 3004 [(2616,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 3)])],
  .comb 3005 [(1981,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 3 3 1)])],
  .comb 3006 [(2806,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 3 1 1 3 1)])],
  .comb 3007 [(2810,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub0 = true := by decide +kernel

def _p_Chart0_Step6_sub1 : List BankStep := [
  .comb 3008 [(2619,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 2 1 3 3)])],
  .comb 3009 [(2260,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 2 3 3)])],
  .comb 3010 [(1982,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 2 3 3 1)])],
  .comb 3011 [(2811,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub1 = true := by decide +kernel

def _p_Chart0_Step6_sub2 : List BankStep := [
  .comb 3012 [(2622,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 3)])],
  .comb 3013 [(2623,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 3 3)])],
  .comb 3014 [(2624,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 2)])],
  .comb 3015 [(2625,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub2 = true := by decide +kernel

def _p_Chart0_Step6_sub3 : List BankStep := [
  .comb 3016 [(2626,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 2)])],
  .comb 3017 [(1984,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 2 3 1)])],
  .comb 3018 [(2263,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 2 3 2)])],
  .comb 3019 [(1985,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub3 = true := by decide +kernel

def _p_Chart0_Step6_sub4 : List BankStep := [
  .comb 3020 [(2817,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 3 1 1)])],
  .comb 3021 [(2058,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 2 3)])],
  .comb 3022 [(2094,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 2 2)])],
  .comb 3023 [(2265,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub4 = true := by decide +kernel

def _p_Chart0_Step6_sub5 : List BankStep := [
  .comb 3024 [(2632,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 2)])],
  .comb 3025 [(2097,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 3 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 4 2 1)])],
  .comb 3026 [(2634,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 3 3)])],
  .comb 3027 [(2061,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 2 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 2 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 3 2 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 1 1 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub5 = true := by decide +kernel

def _p_Chart0_Step6_sub6 : List BankStep := [
  .comb 3028 [(2636,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2)])],
  .comb 3029 [(2824,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3030 [(2638,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 2)])],
  .comb 3031 [(1236,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub6 = true := by decide +kernel

def _p_Chart0_Step6_sub7 : List BankStep := [
  .comb 3032 [(2826,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1)])],
  .comb 3033 [(2828,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 4 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 3 2 2 3 1)])],
  .comb 3034 [(2644,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 2)])],
  .comb 3035 [(1626,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub7 = true := by decide +kernel

def _p_Chart0_Step6_sub8 : List BankStep := [
  .comb 3036 [(2829,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3037 [(2830,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 2 3 1)])],
  .comb 3038 [(1564,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 4 3 1)])],
  .comb 3039 [(2651,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub8 = true := by decide +kernel

def _p_Chart0_Step6_sub9 : List BankStep := [
  .comb 3040 [(2024,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 3 3 1)])],
  .comb 3041 [(1260,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 3 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 4 2 1)])],
  .comb 3042 [(2275,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3043 [(2278,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub9 = true := by decide +kernel

def _p_Chart0_Step6_sub10 : List BankStep := [
  .comb 3044 [(2653,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3045 [(2280,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 4)])],
  .comb 3046 [(2282,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3)])],
  .comb 3047 [(1282,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub10 = true := by decide +kernel

def _p_Chart0_Step6_sub11 : List BankStep := [
  .comb 3048 [(2842,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 4 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1)])],
  .comb 3049 [(2291,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 1 3 4)])],
  .comb 3050 [(2292,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3051 [(2855,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub11 = true := by decide +kernel

def _p_Chart0_Step6_sub12 : List BankStep := [
  .comb 3052 [(2295,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 4)])],
  .comb 3053 [(2659,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3054 [(2296,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3055 [(2297,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub12 = true := by decide +kernel

def _p_Chart0_Step6_sub13 : List BankStep := [
  .comb 3056 [(2298,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 3)])],
  .comb 3057 [(2661,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 2)])],
  .comb 3058 [(2299,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2)])],
  .comb 3059 [(2662,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub13 = true := by decide +kernel

def _p_Chart0_Step6_sub14 : List BankStep := [
  .comb 3060 [(2856,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3061 [(2857,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3062 [(1569,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1)])],
  .comb 3063 [(1328,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 3 2 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 4 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub14 = true := by decide +kernel

def _p_Chart0_Step6_sub15 : List BankStep := [
  .comb 3064 [(2667,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3065 [(1336,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 1)])],
  .comb 3066 [(2863,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 3 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 4 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1)])],
  .comb 3067 [(2867,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub15 = true := by decide +kernel

def _p_Chart0_Step6_sub16 : List BankStep := [
  .comb 3068 [(2673,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 3 3 3)])],
  .comb 3069 [(2675,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 3 3 2)])],
  .comb 3070 [(1639,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 1)])],
  .comb 3071 [(2868,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub16 = true := by decide +kernel

def _p_Chart0_Step6_sub17 : List BankStep := [
  .comb 3072 [(2869,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3073 [(2679,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 1 3 3)])],
  .comb 3074 [(2306,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 2 1 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3075 [(1996,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub17 = true := by decide +kernel

def _p_Chart0_Step6_sub18 : List BankStep := [
  .comb 3076 [(2683,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 1 3 3)])],
  .comb 3077 [(2685,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 2 3 3)])],
  .comb 3078 [(2873,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 3 1 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 3 3)])],
  .comb 3079 [(2687,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub18 = true := by decide +kernel

def _p_Chart0_Step6_sub19 : List BankStep := [
  .comb 3080 [(2688,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3081 [(2690,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2)])],
  .comb 3082 [(2691,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 2)])],
  .comb 3083 [(2878,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub19 = true := by decide +kernel

def _p_Chart0_Step6_sub20 : List BankStep := [
  .comb 3084 [(2879,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 4)])],
  .comb 3085 [(2880,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 4)])],
  .comb 3086 [(2694,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3087 [(2882,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 4 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub20 = true := by decide +kernel

def _p_Chart0_Step6_sub21 : List BankStep := [
  .comb 3088 [(2883,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3089 [(2695,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2)])],
  .comb 3090 [(2696,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 1)])],
  .comb 3091 [(2697,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub21 = true := by decide +kernel

def _p_Chart0_Step6_sub22 : List BankStep := [
  .comb 3092 [(2698,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3)])],
  .comb 3093 [(2889,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 3 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 4 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 3)])],
  .comb 3094 [(2699,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3095 [(2701,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub22 = true := by decide +kernel

def _p_Chart0_Step6_sub23 : List BankStep := [
  .comb 3096 [(2890,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3)])],
  .comb 3097 [(2891,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 2 3 2)])],
  .comb 3098 [(2892,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3099 [(2706,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub23 = true := by decide +kernel

def _p_Chart0_Step6_sub24 : List BankStep := [
  .comb 3100 [(2709,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 2)])],
  .comb 3101 [(2896,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3102 [(2710,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 2 3 1)])],
  .comb 3103 [(2711,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub24 = true := by decide +kernel

def _p_Chart0_Step6_sub25 : List BankStep := [
  .comb 3104 [(2712,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 3 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 1 2 2 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 3)])],
  .comb 3105 [(2900,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 1 3 3)])],
  .comb 3106 [(2901,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 2)])],
  .comb 3107 [(2902,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 3 1 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub25 = true := by decide +kernel

def _p_Chart0_Step6_sub26 : List BankStep := [
  .comb 3108 [(2715,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 2)])],
  .comb 3109 [(2717,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2)])],
  .comb 3110 [(2904,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 4)])],
  .comb 3111 [(2907,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 4 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub26 = true := by decide +kernel

def _p_Chart0_Step6_sub27 : List BankStep := [
  .comb 3112 [(2908,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 4)])],
  .comb 3113 [(2719,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 3 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 4 2 3 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 4 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 3)])],
  .comb 3114 [(2910,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 3 2 1 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 4 2 1 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 3 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 3 2 1 3 3)])],
  .comb 3115 [(2721,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 4 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub27 = true := by decide +kernel

def _p_Chart0_Step6_sub28 : List BankStep := [
  .comb 3116 [(2912,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 3 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 4 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 3 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 3 2 1 3 2)])],
  .comb 3117 [(2722,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 4)])],
  .comb 3118 [(2914,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 4),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 4)])],
  .comb 3119 [(2724,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub28 = true := by decide +kernel

def _p_Chart0_Step6_sub29 : List BankStep := [
  .comb 3120 [(2916,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 1 3 4)])],
  .comb 3121 [(2919,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 4 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3122 [(2726,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 2 3 3 3),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m2 2 2 3 4)])],
  .comb 3123 [(2920,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub29 = true := by decide +kernel

def _p_Chart0_Step6_sub30 : List BankStep := [
  .comb 3124 [(2727,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 1 1 2 4 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 3 3 2)])],
  .comb 3125 [(2922,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(653,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 4 1 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 3 1 2 3 1)])],
  .comb 3126 [(659,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0])],
  .comb 3127 [(675,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub30 = true := by decide +kernel

def _p_Chart0_Step6_sub31 : List BankStep := [
  .comb 3128 [(677,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 2 1 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3129 [(681,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 0 3),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m2 0 2 1 1)])],
  .comb 3130 [(688,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 1 1 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m1 1 3)])],
  .comb 3131 [(692,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m1 0 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 2 1 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub31 = true := by decide +kernel

def _p_Chart0_Step6_sub32 : List BankStep := [
  .comb 3132 [(725,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 3 2 1 3 1)])],
  .comb 3133 [(728,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 3 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3134 [(1695,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3135 [(1631,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub32 = true := by decide +kernel

def _p_Chart0_Step6_sub33 : List BankStep := [
  .comb 3136 [(2030,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 2 3 1)])],
  .comb 3137 [(2106,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 2 2 1)])],
  .comb 3138 [(2359,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .comb 3139 [(2549,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub33 = true := by decide +kernel

def _p_Chart0_Step6_sub34 : List BankStep := [
  .comb 3140 [(2737,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 2 1)])],
  .comb 3141 [(1716,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3142 [(1646,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1)])],
  .comb 3143 [(1859,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub34 = true := by decide +kernel

def _p_Chart0_Step6_sub35 : List BankStep := [
  .comb 3144 [(2154,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3145 [(2368,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 3 2)])],
  .comb 3146 [(2560,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 1)])],
  .comb 3147 [(2942,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub35 = true := by decide +kernel

def _p_Chart0_Step6_sub36 : List BankStep := [
  .comb 3148 [(2004,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 2 1)])],
  .comb 3149 [(2078,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 2 1)])],
  .comb 3150 [(2561,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 2)])],
  .comb 3151 [(2373,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub36 = true := by decide +kernel

def _p_Chart0_Step6_sub37 : List BankStep := [
  .comb 3152 [(2374,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m2 0 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3153 [(2947,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])],
  .comb 3154 [(2752,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])],
  .comb 3155 [(2564,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub37 = true := by decide +kernel

def _p_Chart0_Step6_sub38 : List BankStep := [
  .comb 3156 [(2379,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 2)])],
  .comb 3157 [(2951,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3158 [(2755,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3159 [(2383,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub38 = true := by decide +kernel

def _p_Chart0_Step6_sub39 : List BankStep := [
  .comb 3160 [(2759,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 2 3 1)])],
  .comb 3161 [(2570,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 2 1 3 2)])],
  .comb 3162 [(2957,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 2 2 3 1)])],
  .comb 3163 [(2961,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub39 = true := by decide +kernel

def _p_Chart0_Step6_sub40 : List BankStep := [
  .comb 3164 [(2765,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3165 [(2577,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 1 3 2)])],
  .comb 3166 [(2580,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3167 [(2581,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub40 = true := by decide +kernel

def _p_Chart0_Step6_sub41 : List BankStep := [
  .comb 3168 [(2582,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 3 1)])],
  .comb 3169 [(2394,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3170 [(2395,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 3 1)])],
  .comb 3171 [(2964,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub41 = true := by decide +kernel

def _p_Chart0_Step6_sub42 : List BankStep := [
  .comb 3172 [(2970,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])],
  .comb 3173 [(2586,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 3 2)])],
  .comb 3174 [(2399,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 3 2)])],
  .comb 3175 [(2587,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub42 = true := by decide +kernel

def _p_Chart0_Step6_sub43 : List BankStep := [
  .comb 3176 [(2400,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 3 1)])],
  .comb 3177 [(2773,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 2 2)])],
  .comb 3178 [(2971,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 1 2 2)])],
  .comb 3179 [(2972,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub43 = true := by decide +kernel

def _p_Chart0_Step6_sub44 : List BankStep := [
  .comb 3180 [(2774,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])],
  .comb 3181 [(2973,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 1 2 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 1 1 2 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])],
  .comb 3182 [(2776,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m2 0 3 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 2 2 2)])],
  .comb 3183 [(2590,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub44 = true := by decide +kernel

def _p_Chart0_Step6_sub45 : List BankStep := [
  .comb 3184 [(2976,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 2 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 1 1 2 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])],
  .comb 3185 [(2978,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 3 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 3 3 1)])],
  .comb 3186 [(2982,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 3 3 1)])],
  .comb 3187 [(2599,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub45 = true := by decide +kernel

def _p_Chart0_Step6_sub46 : List BankStep := [
  .comb 3188 [(2414,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 2)])],
  .comb 3189 [(2600,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 3 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 1)])],
  .comb 3190 [(2601,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 2 3 1)])],
  .comb 3191 [(2789,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub46 = true := by decide +kernel

def _p_Chart0_Step6_sub47 : List BankStep := [
  .comb 3192 [(2987,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 2 3 1)])],
  .comb 3193 [(2988,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 2 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 3 2 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 2 2 3)])],
  .comb 3194 [(2792,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 1 1 2 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 2 2 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 2 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 2 3)])],
  .comb 3195 [(2794,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub47 = true := by decide +kernel

def _p_Chart0_Step6_sub48 : List BankStep := [
  .comb 3196 [(2993,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 1 3 1)])],
  .comb 3197 [(2798,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3198 [(2996,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 1)])],
  .comb 3199 [(2799,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub48 = true := by decide +kernel

def _p_Chart0_Step6_sub49 : List BankStep := [
  .comb 3200 [(2997,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3201 [(2424,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2)])],
  .comb 3202 [(3000,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3203 [(2615,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub49 = true := by decide +kernel

def _p_Chart0_Step6_sub50 : List BankStep := [
  .comb 3204 [(2803,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3205 [(3003,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1)])],
  .comb 3206 [(2617,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 2 3 3)])],
  .comb 3207 [(2427,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub50 = true := by decide +kernel

def _p_Chart0_Step6_sub51 : List BankStep := [
  .comb 3208 [(3005,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 3 3 1)])],
  .comb 3209 [(2429,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 2 1 3 3)])],
  .comb 3210 [(2809,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 2 3 3 1)])],
  .comb 3211 [(2620,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub51 = true := by decide +kernel

def _p_Chart0_Step6_sub52 : List BankStep := [
  .comb 3212 [(3010,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 2 3 3 1)])],
  .comb 3213 [(2627,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 3)])],
  .comb 3214 [(2433,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 2 3 3)])],
  .comb 3215 [(3017,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub52 = true := by decide +kernel

def _p_Chart0_Step6_sub53 : List BankStep := [
  .comb 3216 [(2814,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 2 3 1)])],
  .comb 3217 [(2629,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 2 1 3 3)])],
  .comb 3218 [(2630,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 2 3 2)])],
  .comb 3219 [(2631,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub53 = true := by decide +kernel

def _p_Chart0_Step6_sub54 : List BankStep := [
  .comb 3220 [(2435,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 1 3 2)])],
  .comb 3221 [(2436,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 2 3 2)])],
  .comb 3222 [(3019,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 2 3)])],
  .comb 3223 [(2816,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub54 = true := by decide +kernel

def _p_Chart0_Step6_sub55 : List BankStep := [
  .comb 3224 [(3021,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 2 3)])],
  .comb 3225 [(3022,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 2 2)])],
  .comb 3226 [(2818,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 2 2 2)])],
  .comb 3227 [(2438,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub55 = true := by decide +kernel

def _p_Chart0_Step6_sub56 : List BankStep := [
  .comb 3228 [(2633,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 1 3 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 1 1 4 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3229 [(2821,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 2 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 4)])],
  .comb 3230 [(3025,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 1 3 2 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 1 1 4 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 3 2 2)])],
  .comb 3231 [(2635,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub56 = true := by decide +kernel

def _p_Chart0_Step6_sub57 : List BankStep := [
  .comb 3232 [(3027,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 1 2 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 2 3)])],
  .comb 3233 [(3028,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2)])],
  .comb 3234 [(2823,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2)])],
  .comb 3235 [(2640,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub57 = true := by decide +kernel

def _p_Chart0_Step6_sub58 : List BankStep := [
  .comb 3236 [(3031,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1)])],
  .comb 3237 [(2645,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 2)])],
  .comb 3238 [(3035,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3239 [(2649,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub58 = true := by decide +kernel

def _p_Chart0_Step6_sub59 : List BankStep := [
  .comb 3240 [(3038,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3241 [(2650,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1)])],
  .comb 3242 [(2652,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1)])],
  .comb 3243 [(3040,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub59 = true := by decide +kernel

def _p_Chart0_Step6_sub60 : List BankStep := [
  .comb 3244 [(3041,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 2 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 3 2 2)])],
  .comb 3245 [(2453,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 2)])],
  .comb 3246 [(2833,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 1)])],
  .comb 3247 [(2834,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub60 = true := by decide +kernel

def _p_Chart0_Step6_sub61 : List BankStep := [
  .comb 3248 [(2454,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3249 [(2836,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])],
  .comb 3250 [(2655,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3251 [(2457,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub61 = true := by decide +kernel

def _p_Chart0_Step6_sub62 : List BankStep := [
  .comb 3252 [(2458,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 4 1 1 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 2)])],
  .comb 3253 [(3047,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 1)])],
  .comb 3254 [(2840,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 4 3 1)])],
  .comb 3255 [(2841,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub62 = true := by decide +kernel

def _p_Chart0_Step6_sub63 : List BankStep := [
  .comb 3256 [(2463,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 2)])],
  .comb 3257 [(2464,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 3)])],
  .comb 3258 [(2853,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 1)])],
  .comb 3259 [(2854,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub63 = true := by decide +kernel

def _p_Chart0_Step6_sub64 : List BankStep := [
  .comb 3260 [(2470,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 1 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 3)])],
  .comb 3261 [(2664,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 1 3 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 1 1 4 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 2)])],
  .comb 3262 [(2471,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 4 1 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 3 1 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 2)])],
  .comb 3263 [(2665,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub64 = true := by decide +kernel

def _p_Chart0_Step6_sub65 : List BankStep := [
  .comb 3264 [(2472,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 1)])],
  .comb 3265 [(2666,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 1)])],
  .comb 3266 [(3062,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 1)])],
  .comb 3267 [(2858,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 4 1 1 2 1 3 1),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub65 = true := by decide +kernel

def _p_Chart0_Step6_sub66 : List BankStep := [
  .comb 3268 [(2859,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 1)])],
  .comb 3269 [(2860,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 2 2 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 1 1 2 4)])],
  .comb 3270 [(3063,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 1 3 2 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 1 1 4 2 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 3 2 3)])],
  .comb 3271 [(2861,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 4 1 1 2 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 3 1 2 2 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 3 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub66 = true := by decide +kernel

def _p_Chart0_Step6_sub67 : List BankStep := [
  .comb 3272 [(2669,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3273 [(3065,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 1)])],
  .comb 3274 [(2676,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 3)])],
  .comb 3275 [(3070,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub67 = true := by decide +kernel

def _p_Chart0_Step6_sub68 : List BankStep := [
  .comb 3276 [(2680,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 1 3 3)])],
  .comb 3277 [(2483,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 2 2 3 3)])],
  .comb 3278 [(3075,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 3 3 1)])],
  .comb 3279 [(2871,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub68 = true := by decide +kernel

def _p_Chart0_Step6_sub69 : List BankStep := [
  .comb 3280 [(3077,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 3 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 3)])],
  .comb 3281 [(2872,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 2 3 3)])],
  .comb 3282 [(3079,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3283 [(3080,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub69 = true := by decide +kernel

def _p_Chart0_Step6_sub70 : List BankStep := [
  .comb 3284 [(2874,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 2)])],
  .comb 3285 [(2875,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 2)])],
  .comb 3286 [(3081,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3287 [(3082,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub70 = true := by decide +kernel

def _p_Chart0_Step6_sub71 : List BankStep := [
  .comb 3288 [(2876,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 4 3 2)])],
  .comb 3289 [(2877,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 3)])],
  .comb 3290 [(2881,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 4 3 2)])],
  .comb 3291 [(3086,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub71 = true := by decide +kernel

def _p_Chart0_Step6_sub72 : List BankStep := [
  .comb 3292 [(3089,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3293 [(2884,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 2)])],
  .comb 3294 [(2885,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 4 1 1 2 1 3 2),_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 3)])],
  .comb 3295 [(2886,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub72 = true := by decide +kernel

def _p_Chart0_Step6_sub73 : List BankStep := [
  .comb 3296 [(3090,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3297 [(2887,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 2)])],
  .comb 3298 [(3091,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3)])],
  .comb 3299 [(3092,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub73 = true := by decide +kernel

def _p_Chart0_Step6_sub74 : List BankStep := [
  .comb 3300 [(2888,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 3)])],
  .comb 3301 [(3094,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 3)])],
  .comb 3302 [(3095,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 2)])],
  .comb 3303 [(2893,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub74 = true := by decide +kernel

def _p_Chart0_Step6_sub75 : List BankStep := [
  .comb 3304 [(2894,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 2 2 1 3 1)])],
  .comb 3305 [(3099,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 2 1 1 2 1 3 1)])],
  .comb 3306 [(2895,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 2)])],
  .comb 3307 [(3100,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub75 = true := by decide +kernel

def _p_Chart0_Step6_sub76 : List BankStep := [
  .comb 3308 [(3102,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 2 3 1)])],
  .comb 3309 [(3103,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 2 2 2 3 3)])],
  .comb 3310 [(3104,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 3 3 2)])],
  .comb 3311 [(2897,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub76 = true := by decide +kernel

def _p_Chart0_Step6_sub77 : List BankStep := [
  .comb 3312 [(2898,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 2 3 3 2)])],
  .comb 3313 [(2899,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 2 2 2 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 2 2 1 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2)])],
  .comb 3314 [(3108,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 2 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 3 3 2),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 2 3 3)])],
  .comb 3315 [(3109,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub77 = true := by decide +kernel

def _p_Chart0_Step6_sub78 : List BankStep := [
  .comb 3316 [(2903,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 2)])],
  .comb 3317 [(2905,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 2 2 3 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 4 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 4)])],
  .comb 3318 [(2906,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 4 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 3 3 4)])],
  .comb 3319 [(3113,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 3 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 3 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 4 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub78 = true := by decide +kernel

def _p_Chart0_Step6_sub79 : List BankStep := [
  .comb 3320 [(2909,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 3 3 2),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 4 3 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 3)])],
  .comb 3321 [(3115,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 4 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 3 3 2)])],
  .comb 3322 [(2911,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 3 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 4 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 2)])],
  .comb 3323 [(3117,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 2 1 1 2 3 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 3 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub79 = true := by decide +kernel

def _p_Chart0_Step6_sub80 : List BankStep := [
  .comb 3324 [(2913,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 2 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 2 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 3 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 4)])],
  .comb 3325 [(3119,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 1 1 3 2 1 3 4)])],
  .comb 3326 [(2915,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 4 1 1 2 1 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 3 1 1 2 2 3 3),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 4)])],
  .comb 3327 [(2917,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 4 (_p_Chart0_Step6_m3 0 4 2 1 3 1),_p_Chart0_Step6_tP 4 (_p_Chart0_Step6_m4 0 3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub80 = true := by decide +kernel

def _p_Chart0_Step6_sub81 : List BankStep := [
  .comb 3328 [(2918,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 2 2 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 4 3 1)])],
  .comb 3329 [(3122,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 2 2 3 4)])],
  .comb 3330 [(3124,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 1 1 2 4 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 3 3 2)])],
  .comb 3331 [(2921,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 2 3 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub81 = true := by decide +kernel

def _p_Chart0_Step6_sub82 : List BankStep := [
  .comb 3332 [(2923,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(657,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 2 2 1 3 3),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 2 3 4)])],
  .comb 3333 [(2748,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3334 [(2166,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3335 [(2783,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub82 = true := by decide +kernel

def _p_Chart0_Step6_sub83 : List BankStep := [
  .comb 3336 [(2775,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .comb 3337 [(2164,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3338 [(2584,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 2 1 3 1)])],
  .comb 3339 [(2402,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub83 = true := by decide +kernel

def _p_Chart0_Step6_sub84 : List BankStep := [
  .comb 3340 [(2974,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 1 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 0 1 3 1)])],
  .comb 3341 [(2589,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 3 1)])],
  .comb 3342 [(2165,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3343 [(2819,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub84 = true := by decide +kernel

def _p_Chart0_Step6_sub85 : List BankStep := [
  .comb 3344 [(3023,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 1 2 1 3 2)])],
  .comb 3345 [(2396,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2163,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .comb 3346 [(2771,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2729,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 1 3 1)])],
  .comb 3347 [(2772,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2729,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub85 = true := by decide +kernel

def _p_Chart0_Step6_sub86 : List BankStep := [
  .comb 3348 [(2767,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2729,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3349 [(2820,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2729,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 1 1 2 2 3 1)])],
  .comb 3350 [(3229,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2729,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])],
  .comb 3351 [(3131,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 0 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub86 = true := by decide +kernel

def _p_Chart0_Step6_sub87 : List BankStep := [
  .comb 3352 [(3152,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .comb 3353 [(3181,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 2 1)])],
  .comb 3354 [(3128,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 0 1)])],
  .comb 3355 [(3182,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub87 = true := by decide +kernel

def _p_Chart0_Step6_sub88 : List BankStep := [
  .comb 3356 [(3176,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 3 1)])],
  .comb 3357 [(3129,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3358 [(3184,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 2 1)])],
  .comb 3359 [(3168,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub88 = true := by decide +kernel

def _p_Chart0_Step6_sub89 : List BankStep := [
  .comb 3360 [(3170,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3361 [(3179,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])],
  .comb 3362 [(3180,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])],
  .comb 3363 [(3228,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub89 = true := by decide +kernel

def _p_Chart0_Step6_sub90 : List BankStep := [
  .comb 3364 [(3230,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m3 0 1 1 2 2 1)])],
  .comb 3365 [(3130,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(3127,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3366 [(2353,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 2 1)])],
  .divGuard 3367 3366 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub90 = true := by decide +kernel

def _p_Chart0_Step6_sub91 : List BankStep := [
  .comb 3368 [(2392,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3369 [(2579,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 0 1)])],
  .comb 3370 [(3227,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tN 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3371 [(2822,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 2 3 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub91 = true := by decide +kernel

def _p_Chart0_Step6_sub92 : List BankStep := [
  .comb 3372 [(2770,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .comb 3373 [(3151,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2352,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 1 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 2 1)])],
  .comb 3374 [(2535,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0])],
  .comb 3375 [(2536,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub92 = true := by decide +kernel

def _p_Chart0_Step6_sub93 : List BankStep := [
  .comb 3376 [(2537,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3377 [(3165,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 2 1)])],
  .comb 3378 [(2538,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3379 [(3026,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub93 = true := by decide +kernel

def _p_Chart0_Step6_sub94 : List BankStep := [
  .comb 3380 [(3231,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 2 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3381 [(2585,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 1)])],
  .comb 3382 [(3175,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])],
  .comb 3383 [(2588,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub94 = true := by decide +kernel

def _p_Chart0_Step6_sub95 : List BankStep := [
  .comb 3384 [(3183,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 1 2),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m2 1 1 2 1)])],
  .comb 3385 [(2591,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 2 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .comb 3386 [(3150,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2534,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 0 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3387 [(2926,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub95 = true := by decide +kernel

def _p_Chart0_Step6_sub96 : List BankStep := [
  .comb 3388 [(2963,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 3 1)])],
  .comb 3389 [(3024,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tP 2 (_p_Chart0_Step6_m4 0 1 1 1 2 1 3 1)])],
  .comb 3390 [(2966,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 0 1)])],
  .comb 3391 [(3232,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 2 2 1),_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub96 = true := by decide +kernel

def _p_Chart0_Step6_sub97 : List BankStep := [
  .comb 3392 [(2967,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 0 1 3 1)])],
  .comb 3393 [(2968,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 1)])],
  .divGuard 3394 3393 2,
  .comb 3395 [(2969,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub97 = true := by decide +kernel

def _p_Chart0_Step6_sub98 : List BankStep := [
  .divGuard 3396 3395 2,
  .comb 3397 [(3172,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 2 1)])],
  .comb 3398 [(3178,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 0 1 1 1 2 1)])],
  .comb 3399 [(2975,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 1 1 3 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub98 = true := by decide +kernel

def _p_Chart0_Step6_sub99 : List BankStep := [
  .comb 3400 [(2946,[_p_Chart0_Step6_tP 1 _p_Chart0_Step6_m0]),(2925,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 1 1),_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 2 1)])],
  .comb 3401 [(2763,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2167,[_p_Chart0_Step6_tP 1 (_p_Chart0_Step6_m1 1 1)])],
  .comb 3402 [(2959,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2167,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m1 0 1)])],
  .comb 3403 [(2838,[_p_Chart0_Step6_tN 0 _p_Chart0_Step6_m0]),(2167,[_p_Chart0_Step6_tN 0 (_p_Chart0_Step6_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step6_sub99 = true := by decide +kernel

def stepChunk6 : List BankStep := _p_Chart0_Step6_sub0 ++ _p_Chart0_Step6_sub1 ++ _p_Chart0_Step6_sub2 ++ _p_Chart0_Step6_sub3 ++ _p_Chart0_Step6_sub4 ++ _p_Chart0_Step6_sub5 ++ _p_Chart0_Step6_sub6 ++ _p_Chart0_Step6_sub7 ++ _p_Chart0_Step6_sub8 ++ _p_Chart0_Step6_sub9 ++ _p_Chart0_Step6_sub10 ++ _p_Chart0_Step6_sub11 ++ _p_Chart0_Step6_sub12 ++ _p_Chart0_Step6_sub13 ++ _p_Chart0_Step6_sub14 ++ _p_Chart0_Step6_sub15 ++ _p_Chart0_Step6_sub16 ++ _p_Chart0_Step6_sub17 ++ _p_Chart0_Step6_sub18 ++ _p_Chart0_Step6_sub19 ++ _p_Chart0_Step6_sub20 ++ _p_Chart0_Step6_sub21 ++ _p_Chart0_Step6_sub22 ++ _p_Chart0_Step6_sub23 ++ _p_Chart0_Step6_sub24 ++ _p_Chart0_Step6_sub25 ++ _p_Chart0_Step6_sub26 ++ _p_Chart0_Step6_sub27 ++ _p_Chart0_Step6_sub28 ++ _p_Chart0_Step6_sub29 ++ _p_Chart0_Step6_sub30 ++ _p_Chart0_Step6_sub31 ++ _p_Chart0_Step6_sub32 ++ _p_Chart0_Step6_sub33 ++ _p_Chart0_Step6_sub34 ++ _p_Chart0_Step6_sub35 ++ _p_Chart0_Step6_sub36 ++ _p_Chart0_Step6_sub37 ++ _p_Chart0_Step6_sub38 ++ _p_Chart0_Step6_sub39 ++ _p_Chart0_Step6_sub40 ++ _p_Chart0_Step6_sub41 ++ _p_Chart0_Step6_sub42 ++ _p_Chart0_Step6_sub43 ++ _p_Chart0_Step6_sub44 ++ _p_Chart0_Step6_sub45 ++ _p_Chart0_Step6_sub46 ++ _p_Chart0_Step6_sub47 ++ _p_Chart0_Step6_sub48 ++ _p_Chart0_Step6_sub49 ++ _p_Chart0_Step6_sub50 ++ _p_Chart0_Step6_sub51 ++ _p_Chart0_Step6_sub52 ++ _p_Chart0_Step6_sub53 ++ _p_Chart0_Step6_sub54 ++ _p_Chart0_Step6_sub55 ++ _p_Chart0_Step6_sub56 ++ _p_Chart0_Step6_sub57 ++ _p_Chart0_Step6_sub58 ++ _p_Chart0_Step6_sub59 ++ _p_Chart0_Step6_sub60 ++ _p_Chart0_Step6_sub61 ++ _p_Chart0_Step6_sub62 ++ _p_Chart0_Step6_sub63 ++ _p_Chart0_Step6_sub64 ++ _p_Chart0_Step6_sub65 ++ _p_Chart0_Step6_sub66 ++ _p_Chart0_Step6_sub67 ++ _p_Chart0_Step6_sub68 ++ _p_Chart0_Step6_sub69 ++ _p_Chart0_Step6_sub70 ++ _p_Chart0_Step6_sub71 ++ _p_Chart0_Step6_sub72 ++ _p_Chart0_Step6_sub73 ++ _p_Chart0_Step6_sub74 ++ _p_Chart0_Step6_sub75 ++ _p_Chart0_Step6_sub76 ++ _p_Chart0_Step6_sub77 ++ _p_Chart0_Step6_sub78 ++ _p_Chart0_Step6_sub79 ++ _p_Chart0_Step6_sub80 ++ _p_Chart0_Step6_sub81 ++ _p_Chart0_Step6_sub82 ++ _p_Chart0_Step6_sub83 ++ _p_Chart0_Step6_sub84 ++ _p_Chart0_Step6_sub85 ++ _p_Chart0_Step6_sub86 ++ _p_Chart0_Step6_sub87 ++ _p_Chart0_Step6_sub88 ++ _p_Chart0_Step6_sub89 ++ _p_Chart0_Step6_sub90 ++ _p_Chart0_Step6_sub91 ++ _p_Chart0_Step6_sub92 ++ _p_Chart0_Step6_sub93 ++ _p_Chart0_Step6_sub94 ++ _p_Chart0_Step6_sub95 ++ _p_Chart0_Step6_sub96 ++ _p_Chart0_Step6_sub97 ++ _p_Chart0_Step6_sub98 ++ _p_Chart0_Step6_sub99

theorem step6_ok : checkStepChunk bank (deg3Guards 0) stepChunk6 = true := by
  unfold stepChunk6 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
