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
  .comb 3004 [(2616,[tN 0 m0]),(653,[tN 0 (m3 1 1 2 1 3 3)])],
  .comb 3005 [(1981,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 3 3 1)])],
  .comb 3006 [(2806,[tN 0 m0]),(653,[tN 0 (m3 0 3 1 1 3 1)])],
  .comb 3007 [(2810,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 3008 [(2619,[tN 0 m0]),(653,[tP 1 (m2 2 1 3 3)])],
  .comb 3009 [(2260,[tN 0 m0]),(653,[tP 1 (m2 0 2 3 3)])],
  .comb 3010 [(1982,[tN 0 m0]),(653,[tN 0 (m2 2 3 3 1)])],
  .comb 3011 [(2811,[tN 0 m0]),(653,[tN 0 (m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 3012 [(2622,[tN 0 m0]),(653,[tN 0 (m2 1 1 3 3)])],
  .comb 3013 [(2623,[tN 0 m0]),(653,[tP 1 (m1 3 3)])],
  .comb 3014 [(2624,[tN 0 m0]),(653,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 3015 [(2625,[tN 0 m0]),(653,[tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 3016 [(2626,[tN 0 m0]),(653,[tP 1 (m2 1 1 3 2)])],
  .comb 3017 [(1984,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 3018 [(2263,[tN 0 m0]),(653,[tN 0 (m2 0 2 3 2)])],
  .comb 3019 [(1985,[tN 0 m0]),(653,[tN 0 (m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 3020 [(2817,[tN 0 m0]),(653,[tN 0 (m2 0 3 1 1)])],
  .comb 3021 [(2058,[tN 0 m0]),(653,[tP 1 (m1 2 3)])],
  .comb 3022 [(2094,[tN 0 m0]),(653,[tP 1 (m2 1 1 2 2)])],
  .comb 3023 [(2265,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 2 3 3),tP 1 (m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 3024 [(2632,[tN 0 m0]),(653,[tN 1 (m4 0 2 1 1 2 2 3 1),tN 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3025 [(2097,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 3 2 1),tN 0 (m3 0 1 1 4 2 1)])],
  .comb 3026 [(2634,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 1 3 3),tN 0 (m3 0 1 1 2 3 3)])],
  .comb 3027 [(2061,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m3 0 2 1 1 2 3),tN 0 (m3 0 1 1 3 2 2),tN 1 (m3 0 1 1 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 3028 [(2636,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3029 [(2824,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3030 [(2638,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3031 [(1236,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 4 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 3032 [(2826,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3033 [(2828,[tN 0 m0]),(653,[tN 0 (m3 1 4 2 1 3 1),tN 0 (m3 1 3 2 2 3 1)])],
  .comb 3034 [(2644,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3035 [(1626,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 3036 [(2829,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3037 [(2830,[tN 0 m0]),(653,[tP 1 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 3038 [(1564,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 3 3 1),tP 1 (m3 0 1 1 4 3 1)])],
  .comb 3039 [(2651,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 3040 [(2024,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 3 3 1)])],
  .comb 3041 [(1260,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 3 2 1),tP 1 (m3 0 1 1 4 2 1)])],
  .comb 3042 [(2275,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3043 [(2278,[tN 0 m0]),(653,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 3044 [(2653,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3045 [(2280,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 2 2 1 3 4)])],
  .comb 3046 [(2282,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 2 2 1 3 3)])],
  .comb 3047 [(1282,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 1 1 4 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 3048 [(2842,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 2 3 1)])],
  .comb 3049 [(2291,[tN 0 m0]),(653,[tP 1 (m3 1 2 2 2 3 3),tP 1 (m3 1 2 2 1 3 4)])],
  .comb 3050 [(2292,[tN 0 m0]),(653,[tN 1 (m4 0 1 1 3 2 1 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3051 [(2855,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 3052 [(2295,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m4 0 1 1 1 2 1 3 4)])],
  .comb 3053 [(2659,[tN 0 m0]),(653,[tN 1 (m4 0 2 1 1 2 2 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3054 [(2296,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3055 [(2297,[tN 0 m0]),(653,[tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 3056 [(2298,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 3057 [(2661,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 2 2 2 3 1),tP 2 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3058 [(2299,[tN 0 m0]),(653,[tN 1 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 3059 [(2662,[tN 0 m0]),(653,[tN 1 (m4 0 2 1 2 2 1 3 1),tN 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 3060 [(2856,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3061 [(2857,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3062 [(1569,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 1 1 4 2 1 3 1)])],
  .comb 3063 [(1328,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 3 2 2),tN 0 (m3 0 1 1 4 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 3064 [(2667,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3065 [(1336,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 1 1 4 2 2 3 1),tP 2 (m4 0 1 1 3 2 3 3 1)])],
  .comb 3066 [(2863,[tN 0 m0]),(653,[tN 1 (m4 0 3 1 3 2 1 3 1),tN 0 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 2 3 1)])],
  .comb 3067 [(2867,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 3068 [(2673,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 2 3 3),tP 1 (m3 0 1 1 3 3 3)])],
  .comb 3069 [(2675,[tN 0 m0]),(653,[tP 1 (m3 0 2 1 2 3 2),tP 1 (m3 0 1 1 3 3 2)])],
  .comb 3070 [(1639,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 1),tN 1 (m4 0 1 1 2 2 3 3 1)])],
  .comb 3071 [(2868,[tN 0 m0]),(653,[tP 2 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 3072 [(2869,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3073 [(2679,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 1 3 3),tP 1 (m3 1 2 2 1 3 3)])],
  .comb 3074 [(2306,[tN 0 m0]),(653,[tN 1 (m3 0 2 1 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3075 [(1996,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 2 (m3 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 3076 [(2683,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3)])],
  .comb 3077 [(2685,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2),tP 1 (m3 1 2 2 2 3 3)])],
  .comb 3078 [(2873,[tN 0 m0]),(653,[tN 0 (m3 0 3 1 2 3 2),tN 0 (m3 0 2 1 3 3 2),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3)])],
  .comb 3079 [(2687,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 3080 [(2688,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3081 [(2690,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 4 2 1 3 2)])],
  .comb 3082 [(2691,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 1 1 4 2 2 3 2)])],
  .comb 3083 [(2878,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 3084 [(2879,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 2 2 1 3 4)])],
  .comb 3085 [(2880,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 1 2 2 3 3),tN 0 (m4 0 2 1 1 2 1 3 4)])],
  .comb 3086 [(2694,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3087 [(2882,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 3088 [(2883,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3089 [(2695,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 1 1 4 2 1 3 2)])],
  .comb 3090 [(2696,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 1 1 4 2 2 3 1)])],
  .comb 3091 [(2697,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 3092 [(2698,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 1 1 4 2 2 3 2),tP 2 (m4 0 1 1 3 2 3 3 2),tP 1 (m4 0 1 1 3 2 2 3 3)])],
  .comb 3093 [(2889,[tN 0 m0]),(653,[tP 2 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 3)])],
  .comb 3094 [(2699,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3095 [(2701,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 4 2 1 3 2),tN 1 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 3096 [(2890,[tN 0 m0]),(653,[tP 2 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 2 2 1 3 3)])],
  .comb 3097 [(2891,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 2 3 2)])],
  .comb 3098 [(2892,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3099 [(2706,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 3100 [(2709,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 1 3 2)])],
  .comb 3101 [(2896,[tN 0 m0]),(653,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3102 [(2710,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 3103 [(2711,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 3104 [(2712,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 3 3 2),tN 1 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 3105 [(2900,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3)])],
  .comb 3106 [(2901,[tN 0 m0]),(653,[tN 0 (m3 0 2 1 2 3 2),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 3107 [(2902,[tN 0 m0]),(653,[tN 1 (m3 0 3 1 2 3 2),tN 0 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 2 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 3108 [(2715,[tN 0 m0]),(653,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 1 2 2 2 3 2)])],
  .comb 3109 [(2717,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 3 3 2)])],
  .comb 3110 [(2904,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 4)])],
  .comb 3111 [(2907,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 3112 [(2908,[tN 0 m0]),(653,[tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3),tP 1 (m4 0 1 1 3 2 1 3 4)])],
  .comb 3113 [(2719,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 3 2 3 3 2),tP 2 (m4 0 1 1 4 2 3 3 2),tP 2 (m4 0 1 1 3 2 4 3 2),tP 1 (m4 0 1 1 3 2 3 3 3)])],
  .comb 3114 [(2910,[tN 0 m0]),(653,[tN 1 (m4 0 4 1 3 2 1 3 2),tN 1 (m4 0 3 1 4 2 1 3 2),tN 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m4 0 3 1 3 2 1 3 3)])],
  .comb 3115 [(2721,[tN 0 m0]),(653,[tP 2 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 1 1 4 2 3 3 1),tP 2 (m4 0 1 1 3 2 4 3 1),tP 1 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 3116 [(2912,[tN 0 m0]),(653,[tN 1 (m4 0 4 1 3 2 1 3 1),tN 1 (m4 0 3 1 4 2 1 3 1),tN 1 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 3 2 1 3 2)])],
  .comb 3117 [(2722,[tN 0 m0]),(653,[tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 3 3 3),tN 0 (m4 0 1 1 3 2 2 3 3),tN 1 (m4 0 1 1 2 2 3 3 3),tN 1 (m4 0 1 1 2 2 2 3 4)])],
  .comb 3118 [(2914,[tN 0 m0]),(653,[tP 2 (m4 0 3 1 2 2 1 3 3),tP 1 (m4 0 3 1 1 2 2 3 3),tP 1 (m4 0 3 1 1 2 1 3 4),tP 1 (m4 0 2 1 3 2 1 3 3),tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 4)])],
  .comb 3119 [(2724,[tN 0 m0]),(653,[tP 1 (m4 0 2 1 3 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 3120 [(2916,[tN 0 m0]),(653,[tP 1 (m3 1 1 2 2 3 3),tP 1 (m3 1 1 2 1 3 4)])],
  .comb 3121 [(2919,[tN 0 m0]),(653,[tP 1 (m3 0 1 1 4 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3122 [(2726,[tN 0 m0]),(653,[tP 1 (m2 2 3 3 3),tP 2 (m2 2 2 3 4)])],
  .comb 3123 [(2920,[tN 0 m0]),(653,[tN 0 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 3124 [(2727,[tN 0 m0]),(653,[tP 2 (m3 1 1 2 4 3 1),tP 1 (m3 1 1 2 3 3 2)])],
  .comb 3125 [(2922,[tN 0 m0]),(653,[tN 1 (m3 0 4 1 1 3 1),tN 0 (m3 0 3 1 2 3 1)])],
  .comb 3126 [(659,[tN 0 m0]),(657,[tP 1 m0])],
  .comb 3127 [(675,[tN 0 m0]),(657,[tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 3128 [(677,[tN 0 m0]),(657,[tP 1 (m2 0 2 1 1),tP 1 (m1 1 1)])],
  .comb 3129 [(681,[tN 0 m0]),(657,[tN 0 (m1 0 3),tP 2 (m2 0 2 1 1)])],
  .comb 3130 [(688,[tN 0 m0]),(657,[tN 0 (m2 0 1 1 2),tN 1 (m1 1 3)])],
  .comb 3131 [(692,[tN 0 m0]),(657,[tN 1 (m1 0 3),tP 1 (m2 0 2 1 1),tP 1 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 3132 [(725,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 3 2 1 3 1)])],
  .comb 3133 [(728,[tN 0 m0]),(657,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3134 [(1695,[tN 0 m0]),(657,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3135 [(1631,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 3136 [(2030,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 3137 [(2106,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1)])],
  .comb 3138 [(2359,[tN 0 m0]),(657,[tN 0 (m2 1 1 3 1)])],
  .comb 3139 [(2549,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 3140 [(2737,[tN 0 m0]),(657,[tN 0 (m2 1 1 2 1)])],
  .comb 3141 [(1716,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3142 [(1646,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 3143 [(1859,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 3144 [(2154,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3145 [(2368,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 2 3 2)])],
  .comb 3146 [(2560,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 3147 [(2942,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 3148 [(2004,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 3149 [(2078,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 3150 [(2561,[tN 0 m0]),(657,[tP 1 (m2 0 1 3 2),tN 0 (m2 1 1 3 2)])],
  .comb 3151 [(2373,[tN 0 m0]),(657,[tP 1 (m2 1 1 3 2),tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 3152 [(2374,[tN 0 m0]),(657,[tN 1 (m2 0 3 3 1),tP 1 (m3 0 2 1 1 3 1),tN 0 (m3 0 2 2 1 3 1),tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3153 [(2947,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3154 [(2752,[tN 0 m0]),(657,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 3155 [(2564,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 3156 [(2379,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3157 [(2951,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3158 [(2755,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3159 [(2383,[tN 0 m0]),(657,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 3160 [(2759,[tN 0 m0]),(657,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 3161 [(2570,[tN 0 m0]),(657,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 3162 [(2957,[tN 0 m0]),(657,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 3163 [(2961,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 3164 [(2765,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3165 [(2577,[tN 0 m0]),(657,[tN 0 (m2 0 1 3 2)])],
  .comb 3166 [(2580,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3167 [(2581,[tN 0 m0]),(657,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 3168 [(2582,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3169 [(2394,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3170 [(2395,[tN 0 m0]),(657,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3171 [(2964,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 3172 [(2970,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3173 [(2586,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 2 3 2)])],
  .comb 3174 [(2399,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 2 3 2)])],
  .comb 3175 [(2587,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 3176 [(2400,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 3177 [(2773,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 2 2 2)])],
  .comb 3178 [(2971,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 3179 [(2972,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 3180 [(2774,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3181 [(2973,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 1 2 1),tN 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3182 [(2776,[tN 0 m0]),(657,[tN 1 (m2 0 3 2 1),tN 0 (m3 0 2 1 1 2 1),tN 0 (m2 0 2 2 2)])],
  .comb 3183 [(2590,[tN 0 m0]),(657,[tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 3184 [(2976,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 1 2 1),tN 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 3185 [(2978,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 1 3 2 2 3 1),tP 1 (m3 1 2 2 3 3 1)])],
  .comb 3186 [(2982,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])],
  .comb 3187 [(2599,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m2 1 3 3 2),tN 0 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 3188 [(2414,[tN 0 m0]),(657,[tN 0 (m2 0 3 3 2),tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 2 2 1 3 2)])],
  .comb 3189 [(2600,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 3190 [(2601,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 3191 [(2789,[tN 0 m0]),(657,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 3192 [(2987,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 3193 [(2988,[tN 0 m0]),(657,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m2 1 3 2 2),tP 1 (m2 1 2 2 3)])],
  .comb 3194 [(2792,[tN 0 m0]),(657,[tP 2 (m3 0 2 1 1 2 2),tP 1 (m2 0 2 2 3),tP 1 (m3 0 1 1 2 2 2),tP 1 (m3 0 1 1 1 2 3)])],
  .comb 3195 [(2794,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 3196 [(2993,[tN 0 m0]),(657,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 3197 [(2798,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3198 [(2996,[tN 0 m0]),(657,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 3199 [(2799,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 3200 [(2997,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3201 [(2424,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 3202 [(3000,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3203 [(2615,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 3204 [(2803,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3205 [(3003,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 3206 [(2617,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 2 3 3)])],
  .comb 3207 [(2427,[tN 0 m0]),(657,[tN 0 (m3 0 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 3208 [(3005,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 3 3 1)])],
  .comb 3209 [(2429,[tN 0 m0]),(657,[tP 1 (m3 0 1 2 1 3 3)])],
  .comb 3210 [(2809,[tN 0 m0]),(657,[tN 0 (m3 0 1 2 3 3 1)])],
  .comb 3211 [(2620,[tN 0 m0]),(657,[tN 0 (m2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 3212 [(3010,[tN 0 m0]),(657,[tP 1 (m2 2 3 3 1)])],
  .comb 3213 [(2627,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 1 3 3)])],
  .comb 3214 [(2433,[tN 0 m0]),(657,[tN 0 (m2 0 2 3 3)])],
  .comb 3215 [(3017,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 3216 [(2814,[tN 0 m0]),(657,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 3217 [(2629,[tN 0 m0]),(657,[tN 0 (m2 2 1 3 3)])],
  .comb 3218 [(2630,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 3219 [(2631,[tN 0 m0]),(657,[tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 3220 [(2435,[tN 0 m0]),(657,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 3221 [(2436,[tN 0 m0]),(657,[tN 0 (m2 0 2 3 2)])],
  .comb 3222 [(3019,[tN 0 m0]),(657,[tP 1 (m2 1 1 2 3)])],
  .comb 3223 [(2816,[tN 0 m0]),(657,[tN 0 (m2 0 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 3224 [(3021,[tN 0 m0]),(657,[tN 0 (m1 2 3)])],
  .comb 3225 [(3022,[tN 0 m0]),(657,[tN 0 (m2 1 1 2 2)])],
  .comb 3226 [(2818,[tN 0 m0]),(657,[tN 0 (m2 0 2 2 2)])],
  .comb 3227 [(2438,[tN 0 m0]),(657,[tP 1 (m3 0 1 1 2 3 3),tP 1 (m4 0 1 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 3228 [(2633,[tN 0 m0]),(657,[tP 2 (m3 0 2 1 3 3 1),tP 2 (m3 0 1 1 4 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3229 [(2821,[tN 0 m0]),(657,[tN 0 (m3 0 1 1 2 2 3),tN 0 (m3 0 1 1 1 2 4)])],
  .comb 3230 [(3025,[tN 0 m0]),(657,[tP 2 (m3 0 2 1 3 2 1),tP 2 (m3 0 1 1 4 2 1),tP 1 (m3 0 1 1 3 2 2)])],
  .comb 3231 [(2635,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 1 3 3),tN 0 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 3232 [(3027,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 1 2 3),tP 1 (m3 0 1 1 2 2 3)])],
  .comb 3233 [(3028,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3234 [(2823,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3235 [(2640,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 1 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 3236 [(3031,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3237 [(2645,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 3238 [(3035,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3239 [(2649,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 3 2),tN 0 (m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 3240 [(3038,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3241 [(2650,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 3242 [(2652,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3243 [(3040,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 3244 [(3041,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m3 0 1 1 3 2 2)])],
  .comb 3245 [(2453,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 3246 [(2833,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])],
  .comb 3247 [(2834,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 3248 [(2454,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3249 [(2836,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 3250 [(2655,[tN 0 m0]),(657,[tP 2 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3251 [(2457,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 3252 [(2458,[tN 0 m0]),(657,[tP 2 (m4 0 4 1 1 2 1 3 2),tP 2 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 3253 [(3047,[tN 0 m0]),(657,[tP 2 (m4 0 2 1 3 2 2 3 1),tP 2 (m4 0 1 1 4 2 2 3 1),tP 1 (m4 0 1 1 3 2 3 3 1)])],
  .comb 3254 [(2840,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 1 2 4 3 1)])],
  .comb 3255 [(2841,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 2 3 1),tN 1 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 3256 [(2463,[tN 0 m0]),(657,[tP 2 (m4 0 3 1 1 2 1 3 2),tP 2 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 3257 [(2464,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 2 3 3)])],
  .comb 3258 [(2853,[tN 0 m0]),(657,[tN 1 (m4 0 3 1 1 2 2 3 1),tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])],
  .comb 3259 [(2854,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 3260 [(2470,[tN 0 m0]),(657,[tP 1 (m3 0 2 1 2 3 3),tP 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 3261 [(2664,[tN 0 m0]),(657,[tP 2 (m3 0 2 1 3 3 2),tP 2 (m3 0 1 1 4 3 2),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 3262 [(2471,[tN 0 m0]),(657,[tP 2 (m3 0 4 1 1 3 2),tP 2 (m3 0 3 1 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 2)])],
  .comb 3263 [(2665,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 3264 [(2472,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 1 3 1),tN 1 (m4 0 3 1 2 2 1 3 1),tN 0 (m4 0 3 1 1 2 2 3 1)])],
  .comb 3265 [(2666,[tN 0 m0]),(657,[tP 2 (m4 0 2 1 2 2 1 3 1),tP 2 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 3266 [(3062,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 1 3 1),tN 1 (m4 0 1 1 4 2 1 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 3267 [(2858,[tN 0 m0]),(657,[tP 2 (m4 0 4 1 1 2 1 3 1),tP 2 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 3268 [(2859,[tN 0 m0]),(657,[tN 1 (m4 0 3 1 1 2 1 3 1),tN 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 3269 [(2860,[tN 0 m0]),(657,[tN 0 (m3 0 2 1 2 2 3),tN 0 (m3 0 2 1 1 2 4)])],
  .comb 3270 [(3063,[tN 0 m0]),(657,[tP 2 (m3 0 2 1 3 2 2),tP 2 (m3 0 1 1 4 2 2),tP 1 (m3 0 1 1 3 2 3)])],
  .comb 3271 [(2861,[tN 0 m0]),(657,[tN 1 (m3 0 4 1 1 2 2),tN 1 (m3 0 3 1 2 2 2),tN 0 (m3 0 3 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 3272 [(2669,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3273 [(3065,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 1 1 3 2 3 3 1)])],
  .comb 3274 [(2676,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 3275 [(3070,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 3276 [(2680,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 0 (m3 1 2 2 1 3 3)])],
  .comb 3277 [(2483,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 0 (m3 0 1 2 2 3 3)])],
  .comb 3278 [(3075,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 1 2 2 3 3 1)])],
  .comb 3279 [(2871,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 3280 [(3077,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 3281 [(2872,[tN 0 m0]),(657,[tP 1 (m3 0 3 2 2 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m3 0 2 2 3 3 2),tP 1 (m3 0 2 2 2 3 3)])],
  .comb 3282 [(3079,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3283 [(3080,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 3284 [(2874,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3285 [(2875,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3286 [(3081,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3287 [(3082,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 2 3 2),tN 1 (m4 0 1 1 4 2 2 3 2),tN 0 (m4 0 1 1 3 2 3 3 2),tN 0 (m4 0 1 1 3 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 3288 [(2876,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m4 0 2 1 1 2 4 3 2)])],
  .comb 3289 [(2877,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 2 3 2),tN 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 3 1 1 2 3 3 2),tN 0 (m4 0 3 1 1 2 2 3 3)])],
  .comb 3290 [(2881,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 1 2 4 3 2)])],
  .comb 3291 [(3086,[tN 0 m0]),(657,[tP 2 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 3292 [(3089,[tN 0 m0]),(657,[tP 2 (m4 0 2 1 3 2 1 3 2),tP 2 (m4 0 1 1 4 2 1 3 2),tP 1 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3293 [(2884,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 3294 [(2885,[tN 0 m0]),(657,[tP 2 (m4 0 4 1 1 2 1 3 2),tP 2 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2),tP 1 (m4 0 3 1 1 2 1 3 3)])],
  .comb 3295 [(2886,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 3296 [(3090,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 2 3 1),tN 1 (m4 0 1 1 4 2 2 3 1),tN 0 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3297 [(2887,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 2 3 1),tN 1 (m4 0 3 1 2 2 2 3 1),tN 0 (m4 0 3 1 1 2 3 3 1),tN 0 (m4 0 3 1 1 2 2 3 2)])],
  .comb 3298 [(3091,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 1 1 3 2 2 3 3)])],
  .comb 3299 [(3092,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 3300 [(2888,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 2 3 3),tP 1 (m4 0 2 1 1 2 3 3 3)])],
  .comb 3301 [(3094,[tN 0 m0]),(657,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3)])],
  .comb 3302 [(3095,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 3303 [(2893,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 3304 [(2894,[tN 0 m0]),(657,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 3305 [(3099,[tN 0 m0]),(657,[tP 2 (m4 0 2 1 1 2 1 3 1)])],
  .comb 3306 [(2895,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 3307 [(3100,[tN 0 m0]),(657,[tP 1 (m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 3308 [(3102,[tN 0 m0]),(657,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 3309 [(3103,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 1 2 2 2 3 3)])],
  .comb 3310 [(3104,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 3311 [(2897,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m3 0 1 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 3312 [(2898,[tN 0 m0]),(657,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 2 3 3 2)])],
  .comb 3313 [(2899,[tN 0 m0]),(657,[tN 1 (m3 0 2 2 2 3 2),tN 0 (m3 0 2 2 1 3 3),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 3314 [(3108,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 2 3 2),tP 1 (m3 1 1 2 3 3 2),tP 1 (m3 1 1 2 2 3 3)])],
  .comb 3315 [(3109,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 2 3 2),tN 1 (m4 0 1 1 4 2 2 3 2),tN 1 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 3316 [(2903,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 2 3 2),tN 1 (m4 0 3 1 2 2 2 3 2),tN 1 (m4 0 3 1 1 2 3 3 2)])],
  .comb 3317 [(2905,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 2 2 3 3 3),tP 1 (m4 0 2 1 1 2 4 3 3),tP 1 (m4 0 2 1 1 2 3 3 4)])],
  .comb 3318 [(2906,[tN 0 m0]),(657,[tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 1 2 4 3 3),tP 1 (m4 0 1 1 1 2 3 3 4)])],
  .comb 3319 [(3113,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 3 3 2),tN 1 (m4 0 1 1 4 2 3 3 2),tN 1 (m4 0 1 1 3 2 4 3 2),tN 0 (m4 0 1 1 3 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 3320 [(2909,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 3 3 2),tN 1 (m4 0 3 1 2 2 3 3 2),tN 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m4 0 3 1 1 2 3 3 3)])],
  .comb 3321 [(3115,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 3 3 1),tN 1 (m4 0 1 1 4 2 3 3 1),tN 1 (m4 0 1 1 3 2 4 3 1),tN 0 (m4 0 1 1 3 2 3 3 2)])],
  .comb 3322 [(2911,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 3 3 1),tN 1 (m4 0 3 1 2 2 3 3 1),tN 1 (m4 0 3 1 1 2 4 3 1),tN 0 (m4 0 3 1 1 2 3 3 2)])],
  .comb 3323 [(3117,[tN 0 m0]),(657,[tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m4 0 1 1 2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 3324 [(2913,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 2 3 3),tN 1 (m4 0 3 1 2 2 2 3 3),tN 1 (m4 0 3 1 1 2 3 3 3),tN 0 (m4 0 3 1 1 2 2 3 4)])],
  .comb 3325 [(3119,[tN 0 m0]),(657,[tN 1 (m4 0 2 1 3 2 1 3 3),tN 1 (m4 0 1 1 4 2 1 3 3),tN 1 (m4 0 1 1 3 2 2 3 3),tN 0 (m4 0 1 1 3 2 1 3 4)])],
  .comb 3326 [(2915,[tN 0 m0]),(657,[tN 1 (m4 0 4 1 1 2 1 3 3),tN 1 (m4 0 3 1 2 2 1 3 3),tN 1 (m4 0 3 1 1 2 2 3 3),tN 0 (m4 0 3 1 1 2 1 3 4)])],
  .comb 3327 [(2917,[tN 0 m0]),(657,[tP 4 (m3 0 4 2 1 3 1),tP 4 (m4 0 3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 3328 [(2918,[tN 0 m0]),(657,[tP 1 (m3 1 2 2 3 3 1),tP 1 (m3 1 1 2 4 3 1)])],
  .comb 3329 [(3122,[tN 0 m0]),(657,[tN 0 (m2 2 2 3 4)])],
  .comb 3330 [(3124,[tN 0 m0]),(657,[tN 1 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 3331 [(2921,[tN 0 m0]),(657,[tP 2 (m3 0 2 2 3 3 1),tP 1 (m3 0 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 3332 [(2923,[tN 0 m0]),(657,[tP 2 (m3 0 2 2 1 3 3),tP 1 (m2 0 2 3 4)])],
  .comb 3333 [(2748,[tN 0 m0]),(2163,[tN 0 (m1 2 1),tP 1 (m1 3 1)])],
  .comb 3334 [(2166,[tN 0 m0]),(2163,[tP 1 (m1 2 1),tN 0 (m1 3 1)])],
  .comb 3335 [(2783,[tN 0 m0]),(2163,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 3336 [(2775,[tN 0 m0]),(2163,[tN 1 (m2 1 1 3 1)])],
  .comb 3337 [(2164,[tN 0 m0]),(2163,[tN 0 (m1 3 1)])],
  .comb 3338 [(2584,[tN 0 m0]),(2163,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 3339 [(2402,[tN 0 m0]),(2163,[tP 1 (m2 1 1 2 1),tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 3340 [(2974,[tN 0 m0]),(2163,[tN 0 (m2 0 1 2 1),tN 0 (m2 0 1 3 1)])],
  .comb 3341 [(2589,[tN 0 m0]),(2163,[tP 1 (m2 0 1 2 1),tP 1 (m2 0 1 3 1)])],
  .comb 3342 [(2165,[tN 0 m0]),(2163,[tP 2 (m1 3 1)])],
  .comb 3343 [(2819,[tN 0 m0]),(2163,[tP 2 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 3344 [(3023,[tN 0 m0]),(2163,[tN 1 (m3 0 1 2 1 3 2)])],
  .comb 3345 [(2396,[tN 0 m0]),(2163,[tN 0 (m2 1 1 3 1)])],
  .comb 3346 [(2771,[tN 0 m0]),(2729,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 3347 [(2772,[tN 0 m0]),(2729,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 3348 [(2767,[tN 0 m0]),(2729,[tP 1 (m1 3 1)])],
  .comb 3349 [(2820,[tN 0 m0]),(2729,[tP 2 (m3 1 1 2 2 3 1)])],
  .comb 3350 [(3229,[tN 0 m0]),(2729,[tP 2 (m3 0 1 1 1 2 2)])],
  .comb 3351 [(3131,[tN 0 m0]),(3127,[tP 1 (m1 0 1),tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 3352 [(3152,[tN 0 m0]),(3127,[tP 1 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])],
  .comb 3353 [(3181,[tN 0 m0]),(3127,[tP 1 (m2 1 1 2 1)])],
  .comb 3354 [(3128,[tN 0 m0]),(3127,[tN 0 (m1 0 1)])],
  .comb 3355 [(3182,[tN 0 m0]),(3127,[tP 2 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 3356 [(3176,[tN 0 m0]),(3127,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 3357 [(3129,[tN 0 m0]),(3127,[tN 0 (m1 1 1)])],
  .comb 3358 [(3184,[tN 0 m0]),(3127,[tP 1 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])],
  .comb 3359 [(3168,[tN 0 m0]),(3127,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 3360 [(3170,[tN 0 m0]),(3127,[tN 0 (m1 3 1)])],
  .comb 3361 [(3179,[tN 0 m0]),(3127,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3362 [(3180,[tN 0 m0]),(3127,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3363 [(3228,[tN 0 m0]),(3127,[tN 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 3364 [(3230,[tN 0 m0]),(3127,[tN 1 (m3 0 1 1 2 2 1)])],
  .comb 3365 [(3130,[tN 0 m0]),(3127,[tP 2 (m1 1 1)])],
  .comb 3366 [(2353,[tN 0 m0]),(2352,[tP 1 (m1 2 1)])],
  .divGuard 3367 3366 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 3368 [(2392,[tN 0 m0]),(2352,[tP 1 (m1 1 1)])],
  .comb 3369 [(2579,[tN 0 m0]),(2352,[tP 1 (m1 0 1)])],
  .comb 3370 [(3227,[tN 0 m0]),(2352,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3371 [(2822,[tN 0 m0]),(2352,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 3372 [(2770,[tN 0 m0]),(2352,[tN 0 (m2 1 1 3 1)])],
  .comb 3373 [(3151,[tN 0 m0]),(2352,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 3374 [(2535,[tN 0 m0]),(2534,[tN 0 m0])],
  .comb 3375 [(2536,[tN 0 m0]),(2534,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 3376 [(2537,[tN 0 m0]),(2534,[tN 0 (m1 3 1)])],
  .comb 3377 [(3165,[tN 0 m0]),(2534,[tP 1 (m1 2 1)])],
  .comb 3378 [(2538,[tN 0 m0]),(2534,[tP 1 (m1 1 1)])],
  .comb 3379 [(3026,[tN 0 m0]),(2534,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 3380 [(3231,[tN 0 m0]),(2534,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3381 [(2585,[tN 0 m0]),(2534,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 3382 [(3175,[tN 0 m0]),(2534,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 3383 [(2588,[tN 0 m0]),(2534,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 3384 [(3183,[tN 0 m0]),(2534,[tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 3385 [(2591,[tN 0 m0]),(2534,[tP 1 (m2 0 1 2 1),tP 1 (m2 1 1 3 1)])],
  .comb 3386 [(3150,[tN 0 m0]),(2534,[tN 0 (m1 0 1),tP 1 (m1 1 1)])],
  .comb 3387 [(2926,[tP 1 m0]),(2925,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 3388 [(2963,[tP 1 m0]),(2925,[tN 0 (m1 3 1)])],
  .comb 3389 [(3024,[tP 1 m0]),(2925,[tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 3390 [(2966,[tP 1 m0]),(2925,[tN 0 (m1 0 1)])],
  .comb 3391 [(3232,[tP 1 m0]),(2925,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 3392 [(2967,[tP 1 m0]),(2925,[tP 1 (m2 0 1 3 1)])],
  .comb 3393 [(2968,[tP 1 m0]),(2925,[tP 1 (m2 1 1 3 1)])],
  .divGuard 3394 3393 2,
  .comb 3395 [(2969,[tP 1 m0]),(2925,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .divGuard 3396 3395 2,
  .comb 3397 [(3172,[tP 1 m0]),(2925,[tP 1 (m2 1 1 2 1)])],
  .comb 3398 [(3178,[tP 1 m0]),(2925,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 3399 [(2975,[tP 1 m0]),(2925,[tP 1 (m2 1 1 3 1),tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 3400 [(2946,[tP 1 m0]),(2925,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 3401 [(2763,[tN 0 m0]),(2167,[tP 1 (m1 1 1)])],
  .comb 3402 [(2959,[tN 0 m0]),(2167,[tN 0 (m1 0 1)])],
  .comb 3403 [(2838,[tN 0 m0]),(2167,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk6 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step6_ok : checkStepChunk bank (deg3Guards 0) stepChunk6 = true := by
  unfold stepChunk6 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
