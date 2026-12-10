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
  .comb 3043 [(2289,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 1 (m4 0 1 1 3 2 1 3 1),tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3044 [(1631,[tN 0 m0]),(688,[tN 0 (m4 0 4 1 1 2 1 3 1),tN 0 (m4 0 3 1 2 2 1 3 1)])],
  .comb 3045 [(2145,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3046 [(1391,[tN 0 m0]),(688,[tP 1 (m3 0 3 1 1 2 3),tP 2 (m3 0 2 1 2 2 3),tP 2 (m3 0 2 1 1 2 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 3047 [(1393,[tN 0 m0]),(688,[tP 1 (m3 0 4 1 1 2 2),tP 1 (m3 0 3 1 2 2 2)])],
  .comb 3048 [(2631,[tN 0 m0]),(688,[tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 1 2 3 3 3)])],
  .comb 3049 [(1401,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 3 2 1 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 3050 [(2634,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 3051 [(2635,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 3052 [(2637,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3053 [(1767,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3054 [(1700,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 2 2 1 3 1),tN 0 (m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 3055 [(2291,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 3056 [(2428,[tN 0 m0]),(688,[tP 2 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3057 [(2207,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 1 (m3 0 2 2 2 3 1)])],
  .comb 3058 [(2645,[tN 0 m0]),(688,[tN 0 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 2 3 3 2),tN 0 (m3 0 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 3059 [(2432,[tN 0 m0]),(688,[tP 1 (m3 0 3 1 2 3 2),tP 1 (m3 0 2 1 3 3 2),tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m3 0 2 1 2 3 3)])],
  .comb 3060 [(2647,[tN 0 m0]),(688,[tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3061 [(2648,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3062 [(2650,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 1 2 3 3 2),tN 1 (m4 0 2 1 2 2 3 3 2),tN 1 (m4 0 2 1 1 2 4 3 2),tN 0 (m4 0 2 1 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 3063 [(2651,[tN 0 m0]),(688,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 3064 [(2435,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 4)])],
  .comb 3065 [(2436,[tN 0 m0]),(688,[tP 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4)])],
  .comb 3066 [(2437,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 3067 [(2653,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 3 3 2),tP 2 (m4 0 1 1 2 2 3 3 2),tP 2 (m4 0 1 1 1 2 4 3 2),tP 1 (m4 0 1 1 1 2 3 3 3)])],
  .comb 3068 [(2440,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 3 2 1 3 2),tN 1 (m4 0 2 1 4 2 1 3 2),tN 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 3)])],
  .comb 3069 [(2441,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 1 1 4 2 1 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3070 [(2655,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 1 2 2 3 2),tN 1 (m4 0 2 1 2 2 2 3 2),tN 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 2 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 3071 [(2656,[tN 0 m0]),(688,[tN 0 (m4 0 4 1 1 2 1 3 2),tN 0 (m4 0 3 1 2 2 1 3 2)])],
  .comb 3072 [(2657,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 1 2 3 3 1),tN 1 (m4 0 2 1 2 2 3 3 1),tN 1 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3073 [(2658,[tN 0 m0]),(688,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 3074 [(2659,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 3075 [(2442,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 3 2 1 3 2),tN 0 (m4 0 3 1 2 2 2 3 2)])],
  .comb 3076 [(2445,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 2 3 2)])],
  .comb 3077 [(2447,[tN 0 m0]),(688,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 3078 [(2448,[tN 0 m0]),(688,[tN 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 3079 [(2663,[tN 0 m0]),(688,[tP 2 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3080 [(2664,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3081 [(2666,[tN 0 m0]),(688,[tN 0 (m3 0 1 1 2 3 2)])],
  .comb 3082 [(2451,[tN 0 m0]),(688,[tP 1 (m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 3083 [(2668,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 2 2 2 3 3)])],
  .comb 3084 [(2669,[tN 0 m0]),(688,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 2 (m3 0 2 2 2 3 2),tP 1 (m3 0 2 2 1 3 3)])],
  .comb 3085 [(2670,[tN 0 m0]),(688,[tP 1 (m3 0 3 2 1 3 2),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3086 [(2452,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 3087 [(2453,[tN 0 m0]),(688,[tP 1 (m3 0 3 1 1 3 2),tP 2 (m3 0 2 1 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3088 [(2454,[tN 0 m0]),(688,[tP 1 (m3 0 3 1 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 2)])],
  .comb 3089 [(2674,[tN 0 m0]),(688,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 1 2 3 3 2)])],
  .comb 3090 [(2458,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 3091 [(2676,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 1 2 3 3 3),tN 1 (m4 0 2 1 2 2 3 3 3),tN 1 (m4 0 2 1 1 2 4 3 3),tN 1 (m4 0 2 1 1 2 3 3 4)])],
  .comb 3092 [(2677,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 1 2 3 3 3),tN 1 (m4 0 1 1 2 2 3 3 3),tN 1 (m4 0 1 1 1 2 4 3 3),tN 1 (m4 0 1 1 1 2 3 3 4)])],
  .comb 3093 [(2460,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 3 2 1 3 3),tN 1 (m4 0 2 1 4 2 1 3 3),tN 1 (m4 0 2 1 3 2 2 3 3),tN 1 (m4 0 2 1 3 2 1 3 4)])],
  .comb 3094 [(2461,[tN 0 m0]),(688,[tN 0 (m4 0 2 1 3 2 1 3 3),tN 1 (m4 0 1 1 4 2 1 3 3),tN 1 (m4 0 1 1 3 2 2 3 3),tN 1 (m4 0 1 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 3095 [(2679,[tN 0 m0]),(688,[tP 2 (m4 0 4 1 1 2 3 3 2),tP 2 (m4 0 3 1 2 2 3 3 2),tP 2 (m4 0 3 1 1 2 4 3 2),tP 1 (m4 0 3 1 1 2 3 3 3)])],
  .comb 3096 [(2463,[tN 0 m0]),(688,[tP 2 (m4 0 4 1 3 2 1 3 2),tP 2 (m4 0 3 1 4 2 1 3 2),tP 2 (m4 0 3 1 3 2 2 3 2),tP 1 (m4 0 3 1 3 2 1 3 3)])],
  .comb 3097 [(2680,[tN 0 m0]),(688,[tP 2 (m4 0 4 1 1 2 3 3 1),tP 2 (m4 0 3 1 2 2 3 3 1),tP 2 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 3 3 2)])],
  .comb 3098 [(2464,[tN 0 m0]),(688,[tP 2 (m4 0 4 1 3 2 1 3 1),tP 2 (m4 0 3 1 4 2 1 3 1),tP 2 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 3099 [(2681,[tN 0 m0]),(688,[tP 1 (m4 0 4 1 1 2 2 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 3 3 3)])],
  .comb 3100 [(2465,[tN 0 m0]),(688,[tN 0 (m4 0 3 1 2 2 1 3 3),tN 0 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 3 1 1 2 1 3 4)])],
  .comb 3101 [(2683,[tN 0 m0]),(688,[tP 1 (m4 0 4 1 1 2 1 3 3),tP 1 (m4 0 3 1 2 2 1 3 3),tP 1 (m4 0 3 1 1 2 2 3 3)])],
  .comb 3102 [(2468,[tN 0 m0]),(688,[tN 0 (m3 0 1 2 2 3 3),tN 0 (m3 0 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 3103 [(2685,[tN 0 m0]),(688,[tN 0 (m3 0 4 1 1 3 1),tN 0 (m3 0 3 1 2 3 1)])],
  .comb 3104 [(2686,[tN 0 m0]),(688,[tN 2 (m4 0 1 1 1 2 3 3 1),tN 3 (m3 0 1 2 4 3 1),tN 0 (m3 0 1 2 3 3 2)])],
  .comb 3105 [(2469,[tN 0 m0]),(688,[tN 0 (m3 0 2 1 3 3 1),tN 3 (m3 0 1 1 4 3 1),tN 2 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3106 [(2470,[tN 0 m0]),(688,[tP 1 (m3 0 2 1 1 3 3),tP 2 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 3107 [(2687,[tN 0 m0]),(688,[tN 1 (m3 0 3 2 2 3 1),tN 0 (m3 0 3 2 1 3 2)])],
  .comb 3108 [(2471,[tN 0 m0]),(688,[tP 2 (m3 0 4 1 1 3 1),tP 1 (m3 0 3 1 2 3 1)])],
  .comb 3109 [(2688,[tN 0 m0]),(688,[tN 0 (m2 0 3 3 3)])],
  .comb 3110 [(708,[tN 0 m0]),(692,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 3111 [(712,[tN 0 m0]),(692,[tP 1 (m2 0 2 2 1),tP 1 (m1 2 1)])],
  .comb 3112 [(717,[tN 0 m0]),(692,[tN 0 (m2 0 2 2 1),tP 2 (m3 0 1 1 1 2 1)])],
  .comb 3113 [(726,[tN 0 m0]),(692,[tP 1 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3114 [(759,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 3115 [(762,[tN 0 m0]),(692,[tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3116 [(1751,[tN 0 m0]),(692,[tP 1 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1)])],
  .comb 3117 [(2287,[tN 0 m0]),(692,[tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3118 [(846,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 3119 [(849,[tN 0 m0]),(692,[tP 1 (m2 0 1 1 3),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 3120 [(2248,[tN 0 m0]),(692,[tP 1 (m2 0 1 1 2),tP 1 (m1 1 3)])],
  .comb 3121 [(2313,[tN 0 m0]),(692,[tN 0 (m2 2 1 3 1)])],
  .comb 3122 [(2921,[tN 0 m0]),(692,[tN 0 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 3123 [(2253,[tN 0 m0]),(692,[tP 1 (m2 0 1 1 2)])],
  .comb 3124 [(1772,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3125 [(1642,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3126 [(1889,[tN 0 m0]),(692,[tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 3127 [(2711,[tN 0 m0]),(692,[tP 1 (m2 0 1 3 1)])],
  .comb 3128 [(2108,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3129 [(2109,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 3130 [(2258,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 3131 [(2931,[tN 0 m0]),(692,[tN 0 (m2 1 2 2 2)])],
  .comb 3132 [(2933,[tN 0 m0]),(692,[tP 1 (m2 1 2 2 1)])],
  .comb 3133 [(2262,[tN 0 m0]),(692,[tP 1 (m2 0 1 1 2)])],
  .comb 3134 [(2723,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 3135 [(2326,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3136 [(2080,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3137 [(2938,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3138 [(2329,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 3139 [(2941,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3140 [(2729,[tN 0 m0]),(692,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 3141 [(2081,[tN 0 m0]),(692,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 3142 [(2943,[tN 0 m0]),(692,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 3143 [(2733,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 3144 [(2734,[tN 0 m0]),(692,[tN 0 (m2 0 1 3 2)])],
  .comb 3145 [(2735,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3146 [(2736,[tN 0 m0]),(692,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 3147 [(2737,[tN 0 m0]),(692,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3148 [(2084,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3149 [(2340,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3150 [(2341,[tN 0 m0]),(692,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 3151 [(2089,[tN 0 m0]),(692,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 3152 [(2342,[tN 0 m0]),(692,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3153 [(2091,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 3154 [(2949,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 3155 [(2950,[tN 0 m0]),(692,[tP 1 (m2 0 2 2 1)])],
  .comb 3156 [(2343,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 3157 [(2344,[tN 0 m0]),(692,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3158 [(2200,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 3159 [(2347,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3160 [(2348,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 2 3 2)])],
  .comb 3161 [(2749,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3162 [(2957,[tN 0 m0]),(692,[tP 1 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 3163 [(2251,[tN 0 m0]),(692,[tN 0 (m1 1 3)])],
  .comb 3164 [(2960,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 3165 [(2353,[tN 0 m0]),(692,[tN 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])],
  .comb 3166 [(2213,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1),tP 2 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 3167 [(2963,[tN 0 m0]),(692,[tP 2 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 3168 [(2356,[tN 0 m0]),(692,[tN 0 (m3 0 1 1 3 3 2),tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m3 0 1 1 2 3 3)])],
  .comb 3169 [(2967,[tN 0 m0]),(692,[tN 0 (m3 0 3 1 2 3 1),tN 0 (m3 0 2 1 3 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3170 [(2775,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 3171 [(2364,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 1 1 3 3)])],
  .comb 3172 [(1725,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 1 2 3 3 1)])],
  .comb 3173 [(2777,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 3 2 1 3 1),tP 1 (m2 1 3 3 2)])],
  .comb 3174 [(2366,[tN 0 m0]),(692,[tP 1 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 3175 [(2973,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3176 [(2020,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 3177 [(1216,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 1 2 2),tP 2 (m3 0 1 1 2 2 2),tP 2 (m3 0 1 1 1 2 3)])],
  .comb 3178 [(2977,[tN 0 m0]),(692,[tP 2 (m3 0 3 1 1 2 1),tP 2 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 3179 [(2979,[tN 0 m0]),(692,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 3180 [(2981,[tN 0 m0]),(692,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 3181 [(2787,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 3182 [(2982,[tN 0 m0]),(692,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 3183 [(2789,[tN 0 m0]),(692,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 3184 [(2790,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3185 [(2374,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 3186 [(2794,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 3187 [(2795,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 1 3 2)])],
  .comb 3188 [(2989,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3189 [(1741,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3190 [(2797,[tN 0 m0]),(692,[tN 0 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 3191 [(2082,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 3 3 1)])],
  .comb 3192 [(2992,[tN 0 m0]),(692,[tN 0 (m3 0 3 1 1 3 1)])],
  .comb 3193 [(2996,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 3194 [(2800,[tN 0 m0]),(692,[tP 1 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 3195 [(2383,[tN 0 m0]),(692,[tP 1 (m2 0 2 3 3)])],
  .comb 3196 [(2083,[tN 0 m0]),(692,[tN 0 (m2 2 3 3 1)])],
  .comb 3197 [(2997,[tN 0 m0]),(692,[tN 0 (m2 0 3 3 1)])],
  .comb 3198 [(2803,[tN 0 m0]),(692,[tN 0 (m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 3199 [(2804,[tN 0 m0]),(692,[tP 1 (m1 3 3)])],
  .comb 3200 [(2805,[tN 0 m0]),(692,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 3201 [(2806,[tN 0 m0]),(692,[tP 1 (m2 2 1 3 2)])],
  .comb 3202 [(2807,[tN 0 m0]),(692,[tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 3203 [(2085,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 3204 [(2386,[tN 0 m0]),(692,[tN 0 (m2 0 2 3 2)])],
  .comb 3205 [(2086,[tN 0 m0]),(692,[tN 0 (m2 1 1 2 3)])],
  .comb 3206 [(3003,[tN 0 m0]),(692,[tN 0 (m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 3207 [(2190,[tN 0 m0]),(692,[tP 1 (m1 2 3)])],
  .comb 3208 [(2235,[tN 0 m0]),(692,[tP 1 (m2 1 1 2 2)])],
  .comb 3209 [(2388,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 2 3 3),tP 1 (m3 1 1 2 1 3 4)])],
  .comb 3210 [(2813,[tN 0 m0]),(692,[tN 1 (m4 0 2 1 1 2 2 3 1),tN 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 3211 [(2238,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 3 2 1),tN 0 (m3 0 1 1 4 2 1)])],
  .comb 3212 [(2815,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 1 3 3),tN 0 (m3 0 1 1 2 3 3)])],
  .comb 3213 [(2195,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m3 0 2 1 1 2 3),tN 0 (m3 0 1 1 3 2 2),tN 1 (m3 0 1 1 2 2 3)])],
  .comb 3214 [(2817,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 3215 [(3010,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3216 [(2819,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3217 [(1300,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])],
  .comb 3218 [(3012,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 3219 [(3014,[tN 0 m0]),(692,[tN 0 (m3 1 4 2 1 3 1),tN 0 (m3 1 3 2 2 3 1)])],
  .comb 3220 [(2825,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3221 [(1688,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3222 [(3015,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 3223 [(3016,[tN 0 m0]),(692,[tP 1 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 3224 [(1625,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 3 3 1),tP 1 (m3 0 1 1 4 3 1)])],
  .comb 3225 [(2832,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 3 3 1)])],
  .comb 3226 [(2135,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 3227 [(1324,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 3 2 1),tP 1 (m3 0 1 1 4 2 1)])],
  .comb 3228 [(2398,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3229 [(2401,[tN 0 m0]),(692,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 3230 [(2834,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 3231 [(2403,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 2 2 1 3 4)])],
  .comb 3232 [(2405,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 2 2 1 3 3)])],
  .comb 3233 [(1346,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1)])],
  .comb 3234 [(3028,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 3235 [(2414,[tN 0 m0]),(692,[tP 1 (m3 1 2 2 2 3 3),tP 1 (m3 1 2 2 1 3 4)])],
  .comb 3236 [(2415,[tN 0 m0]),(692,[tN 1 (m4 0 1 1 3 2 1 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3237 [(3041,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3238 [(2418,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 3239 [(2840,[tN 0 m0]),(692,[tN 1 (m4 0 2 1 1 2 2 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3240 [(2419,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3241 [(2420,[tN 0 m0]),(692,[tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3)])],
  .comb 3242 [(2421,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 3243 [(2842,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 2 2 2 3 1),tP 2 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3244 [(2422,[tN 0 m0]),(692,[tN 1 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 3245 [(2843,[tN 0 m0]),(692,[tN 1 (m4 0 2 1 2 2 1 3 1),tN 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m3 0 1 1 3 3 2)])],
  .comb 3246 [(3042,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 3247 [(3043,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3248 [(1630,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 1 1 4 2 1 3 1)])],
  .comb 3249 [(1392,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 3 2 2),tN 0 (m3 0 1 1 4 2 2)])],
  .comb 3250 [(2848,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 3251 [(1400,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 1 1 4 2 2 3 1),tP 2 (m4 0 1 1 3 2 3 3 1)])],
  .comb 3252 [(3049,[tN 0 m0]),(692,[tN 1 (m4 0 3 1 3 2 1 3 1),tN 0 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 2 3 1)])],
  .comb 3253 [(3053,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3254 [(2854,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 2 3 3),tP 1 (m3 0 1 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 3255 [(2856,[tN 0 m0]),(692,[tP 1 (m3 0 2 1 2 3 2),tP 1 (m3 0 1 1 3 3 2)])],
  .comb 3256 [(1699,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 1),tN 1 (m4 0 1 1 2 2 3 3 1)])],
  .comb 3257 [(3054,[tN 0 m0]),(692,[tP 2 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3258 [(3055,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 3259 [(2860,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 1 3 3),tP 1 (m3 1 2 2 1 3 3)])],
  .comb 3260 [(2429,[tN 0 m0]),(692,[tN 1 (m3 0 2 1 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3261 [(2100,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 2 (m3 1 2 2 3 3 1)])],
  .comb 3262 [(2864,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 3263 [(2866,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tP 1 (m3 1 2 2 2 3 3)])],
  .comb 3264 [(3059,[tN 0 m0]),(692,[tN 0 (m3 0 3 1 2 3 2),tN 0 (m3 0 2 1 3 3 2),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3)])],
  .comb 3265 [(2868,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3266 [(2869,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 3267 [(2871,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 2)])],
  .comb 3268 [(2872,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 1 1 4 2 2 3 2)])],
  .comb 3269 [(3064,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 2 2 1 3 4)])],
  .comb 3270 [(3065,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 3271 [(3066,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 1 2 2 3 3),tN 0 (m4 0 2 1 1 2 1 3 4)])],
  .comb 3272 [(2875,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3273 [(3068,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2)])],
  .comb 3274 [(3069,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 3275 [(2876,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 1 1 4 2 1 3 2)])],
  .comb 3276 [(2877,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 1 1 4 2 2 3 1)])],
  .comb 3277 [(2878,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 1 1 3 2 2 3 3)])],
  .comb 3278 [(2879,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 1 1 4 2 2 3 2),tP 2 (m4 0 1 1 3 2 3 3 2),tP 1 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 3279 [(3075,[tN 0 m0]),(692,[tP 2 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 3)])],
  .comb 3280 [(2880,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3281 [(2882,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 2),tN 1 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3282 [(3076,[tN 0 m0]),(692,[tP 2 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 3283 [(2884,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 2 2 1 3 3),tN 0 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 1 3 2 1 3 3),tP 1 (m3 1 2 2 2 3 3)])],
  .comb 3284 [(3077,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 2 3 2)])],
  .comb 3285 [(3078,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3286 [(2886,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 3287 [(2889,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 1 3 2)])],
  .comb 3288 [(3082,[tN 0 m0]),(692,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3289 [(2890,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 3290 [(2891,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 3291 [(2892,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 3 3 2),tN 1 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 3292 [(3086,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3)])],
  .comb 3293 [(3087,[tN 0 m0]),(692,[tN 0 (m3 0 2 1 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3294 [(3088,[tN 0 m0]),(692,[tN 1 (m3 0 3 1 2 3 2),tN 0 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 2 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 3295 [(2895,[tN 0 m0]),(692,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 2 2 2 3 2)])],
  .comb 3296 [(2897,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 3 3 2)])],
  .comb 3297 [(3090,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 4)])],
  .comb 3298 [(3093,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 3299 [(3094,[tN 0 m0]),(692,[tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 4)])],
  .comb 3300 [(2899,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 3 2 3 3 2),tP 2 (m4 0 1 1 4 2 3 3 2),tP 2 (m4 0 1 1 3 2 4 3 2),tP 1 (m4 0 1 1 3 2 3 3 3)])],
  .comb 3301 [(3096,[tN 0 m0]),(692,[tN 1 (m4 0 4 1 3 2 1 3 2),tN 1 (m4 0 3 1 4 2 1 3 2),tN 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m4 0 3 1 3 2 1 3 3)])],
  .comb 3302 [(2901,[tN 0 m0]),(692,[tP 2 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 1 1 4 2 3 3 1),tP 2 (m4 0 1 1 3 2 4 3 1),tP 1 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 3303 [(3098,[tN 0 m0]),(692,[tN 1 (m4 0 4 1 3 2 1 3 1),tN 1 (m4 0 3 1 4 2 1 3 1),tN 1 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 3 2 1 3 2)])],
  .comb 3304 [(2902,[tN 0 m0]),(692,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 1 1 3 2 2 3 3),tN 1 (m4 0 1 1 2 2 3 3 3),tN 1 (m4 0 1 1 2 2 2 3 4)])],
  .comb 3305 [(3100,[tN 0 m0]),(692,[tP 2 (m4 0 3 1 2 2 1 3 3),tP 1 (m4 0 3 1 1 2 2 3 3),tP 1 (m4 0 3 1 1 2 1 3 4),tP 1 (m4 0 2 1 3 2 1 3 3),tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 4)])],
  .comb 3306 [(2904,[tN 0 m0]),(692,[tP 1 (m4 0 2 1 3 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 3307 [(3102,[tN 0 m0]),(692,[tP 1 (m3 1 1 2 2 3 3),tP 1 (m3 1 1 2 1 3 4)])],
  .comb 3308 [(3105,[tN 0 m0]),(692,[tP 1 (m3 0 1 1 4 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3309 [(2906,[tN 0 m0]),(692,[tP 1 (m2 2 3 3 3),tP 2 (m2 2 2 3 4)])],
  .comb 3310 [(3106,[tN 0 m0]),(692,[tN 0 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 3311 [(2907,[tN 0 m0]),(692,[tP 2 (m3 1 1 2 4 3 1),tP 1 (m3 1 1 2 3 3 2)])],
  .comb 3312 [(3108,[tN 0 m0]),(692,[tN 1 (m3 0 4 1 1 3 1),tN 0 (m3 0 3 1 2 3 1)])],
  .comb 3313 [(696,[tN 0 m0]),(694,[tP 1 m0])],
  .comb 3314 [(710,[tN 0 m0]),(694,[tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 3315 [(713,[tN 0 m0]),(694,[tP 1 (m2 0 2 1 1),tP 1 (m1 1 1)])],
  .comb 3316 [(765,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 3 2 1 3 1)])],
  .comb 3317 [(768,[tN 0 m0]),(694,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3318 [(1752,[tN 0 m0]),(694,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 3319 [(2146,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 3320 [(2486,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 3321 [(2488,[tN 0 m0]),(694,[tN 0 (m2 1 1 3 1)])],
  .comb 3322 [(2252,[tN 0 m0]),(694,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 3323 [(3123,[tN 0 m0]),(694,[tP 1 (m2 0 2 2 1)])],
  .comb 3324 [(1773,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3325 [(1706,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3326 [(1920,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 3327 [(2295,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3328 [(2712,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 3329 [(2929,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3330 [(3128,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 3331 [(2110,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 3332 [(2217,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 3333 [(2502,[tN 0 m0]),(694,[tP 1 (m2 1 1 3 2),tN 0 (m2 2 1 3 2)])],
  .comb 3334 [(2932,[tN 0 m0]),(694,[tP 1 (m2 1 1 2 2),tN 0 (m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 3335 [(2504,[tN 0 m0]),(694,[tP 1 (m2 1 1 3 2),tN 0 (m2 2 1 3 2)])],
  .comb 3336 [(2714,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 1 (m2 1 3 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 3337 [(2505,[tN 0 m0]),(694,[tN 1 (m2 0 3 3 1),tP 1 (m3 0 2 1 1 3 1),tN 0 (m3 0 2 2 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3338 [(2506,[tN 0 m0]),(694,[tP 1 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 3339 [(2719,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 3340 [(2720,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 3341 [(2721,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 3342 [(2722,[tN 0 m0]),(694,[tP 1 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 3343 [(3133,[tN 0 m0]),(694,[tP 1 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3344 [(2512,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 2 2 1 3 2),tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3345 [(2724,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3346 [(2514,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 3347 [(3136,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3348 [(2937,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3349 [(2518,[tN 0 m0]),(694,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 3350 [(2940,[tN 0 m0]),(694,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 3351 [(2730,[tN 0 m0]),(694,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 3352 [(3141,[tN 0 m0]),(694,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 3353 [(3148,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3354 [(2946,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 3355 [(2740,[tN 0 m0]),(694,[tN 0 (m2 0 1 3 2)])],
  .comb 3356 [(2743,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3357 [(2744,[tN 0 m0]),(694,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3358 [(2745,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 3359 [(2529,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3360 [(3151,[tN 0 m0]),(694,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3361 [(2530,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3362 [(3153,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 3363 [(2948,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3364 [(2951,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3365 [(2532,[tN 0 m0]),(694,[tN 0 (m2 1 2 3 2)])],
  .comb 3366 [(2746,[tN 0 m0]),(694,[tP 1 (m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 3367 [(2533,[tN 0 m0]),(694,[tN 0 (m2 1 2 3 2)])],
  .comb 3368 [(2534,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 3369 [(2535,[tN 0 m0]),(694,[tN 1 (m3 0 2 1 1 3 1)])],
  .comb 3370 [(3158,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 3371 [(2750,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 2 3 2)])],
  .comb 3372 [(2538,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 2 3 2)])],
  .comb 3373 [(2539,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 2 3 2)])],
  .comb 3374 [(2751,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 3375 [(2752,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3376 [(2540,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3377 [(2541,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 3378 [(2543,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 3379 [(2756,[tN 0 m0]),(694,[tP 1 (m2 1 2 3 2)])],
  .comb 3380 [(2757,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 3381 [(2758,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 3382 [(3163,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 3383 [(2759,[tN 0 m0]),(694,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 3384 [(2760,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 3385 [(2548,[tN 0 m0]),(694,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 3386 [(2761,[tN 0 m0]),(694,[tP 2 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 3387 [(2762,[tN 0 m0]),(694,[tP 1 (m3 0 2 1 1 3 1),tN 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3388 [(2553,[tN 0 m0]),(694,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 3389 [(2554,[tN 0 m0]),(694,[tP 2 (m2 0 3 3 1),tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 2 2 1 3 1)])],
  .comb 3390 [(2768,[tN 0 m0]),(694,[tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 3391 [(2769,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 3392 [(2770,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 3 1),tN 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3393 [(3166,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3394 [(3172,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 3395 [(2778,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m2 1 3 3 2),tN 0 (m3 1 2 2 1 3 2)])],
  .comb 3396 [(2567,[tN 0 m0]),(694,[tN 0 (m2 0 3 3 2),tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 2 2 1 3 2)])],
  .comb 3397 [(2780,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 1 3 2),tN 0 (m2 1 2 3 2),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 3398 [(2569,[tN 0 m0]),(694,[tN 0 (m2 0 2 3 2),tN 0 (m3 0 1 1 1 3 2),tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 3399 [(2781,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 3400 [(2570,[tN 0 m0]),(694,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 3401 [(2974,[tN 0 m0]),(694,[tP 1 (m3 0 3 2 1 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 2 2 3 1)])],
  .comb 3402 [(2782,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 3403 [(2571,[tN 0 m0]),(694,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 3404 [(2975,[tN 0 m0]),(694,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 3405 [(3176,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 3406 [(2976,[tN 0 m0]),(694,[tN 0 (m2 0 3 2 2),tN 0 (m3 0 2 1 1 2 2),tN 0 (m2 0 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 3407 [(3177,[tN 0 m0]),(694,[tN 0 (m3 0 2 1 1 2 2),tN 1 (m3 0 1 1 2 2 2),tN 1 (m3 0 1 1 1 2 3)])],
  .comb 3408 [(2784,[tN 0 m0]),(694,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1)])],
  .comb 3409 [(2980,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3410 [(3181,[tN 0 m0]),(694,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 3411 [(2983,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3412 [(3183,[tN 0 m0]),(694,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 3413 [(2984,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3414 [(2985,[tN 0 m0]),(694,[tN 0 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 3415 [(3184,[tN 0 m0]),(694,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3416 [(2582,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 3417 [(3186,[tN 0 m0]),(694,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3418 [(2796,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 3419 [(2988,[tN 0 m0]),(694,[tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3420 [(3189,[tN 0 m0]),(694,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3421 [(2798,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 2 3 3)])],
  .comb 3422 [(2585,[tN 0 m0]),(694,[tN 0 (m3 0 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 3423 [(3191,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 3 3 1)])],
  .comb 3424 [(2991,[tN 0 m0]),(694,[tP 1 (m3 0 2 2 3 3 1)])],
  .comb 3425 [(2587,[tN 0 m0]),(694,[tP 1 (m3 0 1 2 1 3 3)])],
  .comb 3426 [(2995,[tN 0 m0]),(694,[tN 0 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 3427 [(2801,[tN 0 m0]),(694,[tN 0 (m2 2 2 3 3)])],
  .comb 3428 [(3196,[tN 0 m0]),(694,[tP 1 (m2 2 3 3 1)])],
  .comb 3429 [(2808,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 1 3 3)])],
  .comb 3430 [(2591,[tN 0 m0]),(694,[tN 0 (m2 0 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 3431 [(3203,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 3432 [(3000,[tN 0 m0]),(694,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 3433 [(2810,[tN 0 m0]),(694,[tN 0 (m2 2 1 3 3)])],
  .comb 3434 [(2811,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 3435 [(2812,[tN 0 m0]),(694,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 3436 [(2593,[tN 0 m0]),(694,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 3437 [(2594,[tN 0 m0]),(694,[tN 0 (m2 0 2 3 2)])],
  .comb 3438 [(3205,[tN 0 m0]),(694,[tP 1 (m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 3439 [(3002,[tN 0 m0]),(694,[tN 0 (m2 0 2 2 3)])],
  .comb 3440 [(3207,[tN 0 m0]),(694,[tN 0 (m1 2 3)])],
  .comb 3441 [(3208,[tN 0 m0]),(694,[tN 0 (m2 1 1 2 2)])],
  .comb 3442 [(3004,[tN 0 m0]),(694,[tN 0 (m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk6 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step6_ok : checkStepChunk bank (deg3Guards 1) stepChunk6 = true := by
  unfold stepChunk6 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
