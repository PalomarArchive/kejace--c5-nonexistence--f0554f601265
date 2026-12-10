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
  .comb 5043 [(2788,[tP 1 m0]),(4886,[tN 0 (m2 0 1 2 1)])],
  .comb 5044 [(4116,[tP 1 m0]),(4886,[tP 1 (m2 0 1 1 1)])],
  .comb 5045 [(4912,[tP 1 m0]),(4886,[tN 0 (m1 1 2)])],
  .comb 5046 [(4118,[tP 1 m0]),(4886,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 5047 [(4875,[tP 1 m0]),(4886,[tN 0 (m2 0 1 1 1)])],
  .comb 5048 [(4876,[tP 1 m0]),(4886,[tN 0 (m2 0 1 1 1)])],
  .comb 5049 [(4102,[tP 1 m0]),(4886,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5050 [(4951,[tP 1 m0]),(4886,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 5051 [(4119,[tP 1 m0]),(4886,[tN 0 (m3 1 2 2 1 3 2),tN 0 (m2 1 2 3 1)])],
  .comb 5052 [(4877,[tP 1 m0]),(4886,[tP 1 (m1 1 2)])],
  .comb 5053 [(4915,[tP 1 m0]),(4886,[tP 1 (m2 2 1 3 2),tP 1 (m1 3 1)])],
  .comb 5054 [(4916,[tP 1 m0]),(4886,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 5055 [(4792,[tP 1 m0]),(4886,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 5056 [(4953,[tP 1 m0]),(4886,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 5057 [(4112,[tP 1 m0]),(4886,[tP 1 (m3 1 1 2 3 3 2)])],
  .comb 5058 [(4121,[tP 1 m0]),(4886,[tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 5059 5058 2,
  .divGuard 5060 5059 3,
  .comb 5061 [(4917,[tP 1 m0]),(4886,[tP 1 (m2 1 2 2 2),tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 5062 [(4879,[tP 1 m0]),(4886,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 5063 [(5012,[tP 1 m0]),(4886,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 5064 [(4646,[tP 1 m0]),(4886,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5065 [(4814,[tP 1 m0]),(4886,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5066 [(4922,[tP 1 m0]),(4886,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 5067 [(4924,[tP 1 m0]),(4886,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 5068 [(4126,[tP 1 m0]),(4886,[tP 1 m0])],
  .divGuard 5069 5068 2,
  .divGuard 5070 5069 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 5071 [(4957,[tP 1 m0]),(4886,[tP 1 (m3 1 2 2 2 3 1)])],
  .comb 5072 [(4926,[tP 1 m0]),(4886,[tP 1 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 5073 [(4884,[tP 1 m0]),(4886,[tN 0 m0])],
  .divGuard 5074 5073 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .divGuard 5075 5074 3,
  .comb 5076 [(4130,[tP 1 m0]),(4886,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 5077 [(4930,[tP 1 m0]),(4886,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5078 [(4132,[tP 1 m0]),(4886,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 5079 [(4889,[tP 1 m0]),(4886,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 5080 [(4931,[tP 1 m0]),(4886,[tN 1 (m3 0 1 1 2 2 2)])],
  .comb 5081 [(4891,[tP 1 m0]),(4886,[tP 2 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 5082 [(2844,[tP 1 m0]),(4886,[tP 2 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 5083 [(4134,[tP 1 m0]),(4886,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5084 [(4892,[tP 1 m0]),(4886,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 5085 [(4933,[tP 1 m0]),(4886,[tP 1 (m2 1 1 2 1),tN 0 (m2 1 1 3 1)])],
  .comb 5086 [(2859,[tP 1 m0]),(4886,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 5087 [(4113,[tP 1 m0]),(4886,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 5088 [(4894,[tP 1 m0]),(4886,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 5089 [(4935,[tP 1 m0]),(4886,[tN 0 (m4 0 1 1 3 2 1 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 5090 [(4936,[tP 1 m0]),(4886,[tP 1 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 5091 [(4897,[tP 1 m0]),(4886,[tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 5092 [(4937,[tP 1 m0]),(4886,[tN 0 (m2 1 2 2 1)])],
  .comb 5093 [(4898,[tP 1 m0]),(4886,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5094 [(5031,[tP 1 m0]),(4886,[tP 1 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 5095 [(4861,[tP 1 m0]),(4886,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5096 [(4671,[tP 1 m0]),(4886,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5097 [(5032,[tP 1 m0]),(4886,[tP 1 (m2 0 1 1 2)])],
  .comb 5098 [(5037,[tP 1 m0]),(4886,[tN 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 5099 [(4904,[tP 1 m0]),(4886,[tP 2 (m2 0 1 1 3),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5100 [(4149,[tP 1 m0]),(4886,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m3 0 1 1 2 3 1)])],
  .comb 5101 [(4153,[tP 1 m0]),(4886,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 5102 [(4651,[tP 1 m0]),(5075,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 5103 [(4430,[tP 1 m0]),(5075,[tP 1 (m2 0 1 1 1)])],
  .comb 5104 [(3558,[tP 1 m0]),(5075,[tN 0 (m2 1 1 3 1)])],
  .comb 5105 [(3562,[tP 1 m0]),(5075,[tP 1 (m2 1 1 3 1)])],
  .comb 5106 [(3563,[tP 1 m0]),(5075,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 5107 [(5052,[tP 1 m0]),(5075,[tN 0 (m2 1 1 2 1)])],
  .comb 5108 [(4483,[tP 1 m0]),(5075,[tN 0 (m2 0 1 2 1)])],
  .comb 5109 [(3565,[tP 1 m0]),(5075,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 5110 [(2642,[tP 1 m0]),(5075,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 5111 [(3569,[tP 1 m0]),(5075,[tN 0 (m2 2 1 3 1)])],
  .comb 5112 [(3616,[tP 1 m0]),(5060,[tP 1 (m1 2 1),tN 0 (m1 3 1)])],
  .divGuard 5113 5112 1,
  .comb 5114 [(4552,[tP 1 m0]),(5060,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 5115 [(3413,[tP 1 m0]),(5060,[tN 0 (m2 0 1 1 1)])],
  .comb 5116 [(3414,[tP 1 m0]),(5060,[tP 1 (m2 0 1 2 1)])],
  .divGuard 5117 5116 1,
  .comb 5118 [(5070,[tP 1 m0]),(5060,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 5119 [(5049,[tP 1 m0]),(5060,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 5120 [(5051,[tP 1 m0]),(5060,[tN 0 (m2 1 1 3 2)])],
  .comb 5121 [(2917,[tP 1 m0]),(5060,[tP 1 (m1 2 1)])],
  .comb 5122 [(4573,[tP 1 m0]),(5060,[tP 1 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 5123 [(3404,[tP 1 m0]),(5060,[tP 1 (m2 0 1 2 1)])],
  .comb 5124 [(5100,[tP 1 m0]),(5060,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 5125 [(5057,[tP 1 m0]),(5060,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 5126 [(3056,[tP 1 m0]),(5060,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 5127 [(5087,[tP 1 m0]),(5060,[tP 1 (m2 1 1 3 1)])],
  .comb 5128 [(4910,[tP 1 m0]),(5106,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5129 [(2936,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5130 [(2986,[tP 1 m0]),(5106,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 5131 [(4911,[tP 1 m0]),(5106,[tN 0 (m2 0 1 3 1)])],
  .comb 5132 [(5048,[tP 1 m0]),(5106,[tP 1 (m2 0 1 1 1)])],
  .comb 5133 [(5001,[tP 1 m0]),(5106,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 5134 [(5119,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 5135 [(5120,[tP 1 m0]),(5106,[tN 0 (m3 1 2 2 1 3 2)])],
  .comb 5136 [(5050,[tP 1 m0]),(5106,[tN 0 (m2 2 2 3 2)])],
  .comb 5137 [(5053,[tP 1 m0]),(5106,[tP 1 (m2 2 1 3 2)])],
  .comb 5138 [(5055,[tP 1 m0]),(5106,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 5139 [(4374,[tP 1 m0]),(5106,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5140 [(4794,[tP 1 m0]),(5106,[tN 0 (m2 0 2 2 1)])],
  .comb 5141 [(5056,[tP 1 m0]),(5106,[tP 1 (m2 2 2 3 2)])],
  .comb 5142 [(5109,[tP 1 m0]),(5106,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 5143 [(5061,[tP 1 m0]),(5106,[tP 2 (m3 1 1 2 2 3 1)])],
  .comb 5144 [(5062,[tP 1 m0]),(5106,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 5145 [(4918,[tP 1 m0]),(5106,[tP 2 (m3 0 1 2 2 3 1)])],
  .comb 5146 [(4767,[tP 1 m0]),(5106,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 5147 [(4919,[tP 1 m0]),(5106,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5148 [(4920,[tP 1 m0]),(5106,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5149 [(5063,[tP 1 m0]),(5106,[tP 1 (m3 0 1 2 3 3 1)])],
  .comb 5150 [(5064,[tP 1 m0]),(5106,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 5151 [(4840,[tP 1 m0]),(5106,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5152 [(4921,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5153 [(5066,[tP 1 m0]),(5106,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5154 [(4923,[tP 1 m0]),(5106,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 5155 [(5102,[tP 1 m0]),(5106,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5156 [(5114,[tP 1 m0]),(5106,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5157 [(4950,[tP 1 m0]),(5106,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 5158 [(4952,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 5159 [(5067,[tP 1 m0]),(5106,[tP 1 (m3 1 1 2 2 3 1),tN 0 (m2 1 1 3 1)])],
  .comb 5160 [(4960,[tP 1 m0]),(5106,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5161 [(5015,[tP 1 m0]),(5106,[tP 1 (m3 0 1 2 2 3 2)])],
  .comb 5162 [(5072,[tP 1 m0]),(5106,[tP 2 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 5163 [(4959,[tP 1 m0]),(5106,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 5164 [(4929,[tP 1 m0]),(5106,[tP 1 (m3 0 1 2 3 3 1)])],
  .comb 5165 [(4927,[tP 1 m0]),(5106,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 5166 [(4928,[tP 1 m0]),(5106,[tN 0 (m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 5167 [(5080,[tP 1 m0]),(5106,[tN 0 (m3 0 1 1 1 2 3)])],
  .comb 5168 [(5081,[tP 1 m0]),(5106,[tP 2 (m3 0 1 1 2 2 2)])],
  .comb 5169 [(4786,[tP 1 m0]),(5106,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5170 [(5082,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 5171 [(5121,[tP 1 m0]),(5106,[tN 0 (m1 2 3)])],
  .comb 5172 [(4789,[tP 1 m0]),(5106,[tP 1 (m2 0 1 2 1)])],
  .comb 5173 [(5122,[tP 1 m0]),(5106,[tN 0 (m3 0 3 1 1 2 2)])],
  .comb 5174 [(4799,[tP 1 m0]),(5106,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 5175 [(5084,[tP 1 m0]),(5106,[tN 0 (m3 0 2 1 1 2 2)])],
  .comb 5176 [(5126,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5177 [(5127,[tP 1 m0]),(5106,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 5178 [(5111,[tP 1 m0]),(5106,[tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .divGuard 5179 5178 3,
  .comb 5180 [(4934,[tP 1 m0]),(5106,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 5181 [(5088,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5182 [(5089,[tP 1 m0]),(5106,[tN 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 5183 [(4985,[tP 1 m0]),(5106,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5184 [(5092,[tP 1 m0]),(5106,[tP 1 (m2 1 1 2 2)])],
  .comb 5185 [(4987,[tP 1 m0]),(5106,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 5186 [(4941,[tP 1 m0]),(5106,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 5187 [(4781,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5188 [(4954,[tP 1 m0]),(5106,[tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 5189 [(4943,[tP 1 m0]),(5106,[tN 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5190 [(4944,[tP 1 m0]),(5106,[tP 2 (m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 5191 [(4791,[tP 1 m0]),(5106,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5192 [(5098,[tP 1 m0]),(5106,[tP 1 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 5193 [(5099,[tP 1 m0]),(5106,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5194 [(5124,[tP 1 m0]),(5106,[tN 0 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 5195 [(5038,[tP 1 m0]),(5106,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 5196 [(4798,[tP 1 m0]),(5106,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 5197 [(4949,[tP 1 m0]),(5106,[tP 1 (m2 1 1 2 2)])],
  .comb 5198 [(5016,[tP 1 m0]),(5106,[tN 0 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 5199 [(5090,[tP 1 m0]),(5106,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5200 [(5123,[tP 1 m0]),(5106,[tN 0 (m2 0 2 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 5201 [(5077,[tP 1 m0]),(5106,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5202 [(5091,[tP 1 m0]),(5106,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 5203 [(4812,[tP 1 m0]),(4975,[tP 1 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 5204 [(4092,[tP 1 m0]),(4975,[tN 0 (m2 1 1 3 1)])],
  .comb 5205 [(4973,[tP 1 m0]),(4975,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 5206 [(5042,[tP 1 m0]),(4975,[tN 0 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 5207 [(4174,[tP 1 m0]),(4975,[tP 1 (m3 1 1 2 3 3 2)])],
  .comb 5208 [(3422,[tP 1 m0]),(4975,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 5209 [(4637,[tP 1 m0]),(4975,[tP 1 (m2 0 1 3 1)])],
  .comb 5210 [(4961,[tP 1 m0]),(4975,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 5211 [(3757,[tP 1 m0]),(4975,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5212 [(4175,[tP 1 m0]),(4975,[tP 1 (m2 2 2 3 2)])],
  .comb 5213 [(4638,[tP 1 m0]),(4975,[tN 0 (m2 0 1 1 1)])],
  .comb 5214 [(4962,[tP 1 m0]),(4975,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 5215 [(4641,[tP 1 m0]),(4975,[tN 0 (m2 0 2 2 1)])],
  .comb 5216 [(5138,[tP 1 m0]),(4975,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5217 [(4640,[tP 1 m0]),(4975,[tN 0 (m3 0 1 2 1 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 5218 [(4642,[tP 1 m0]),(4975,[tP 1 (m3 0 1 2 2 3 1),tN 0 (m2 2 2 3 2),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 5219 [(4187,[tP 1 m0]),(4975,[tP 1 (m2 1 1 2 3)])],
  .comb 5220 [(4831,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2),tN 0 (m2 1 1 2 2)])],
  .comb 5221 [(4438,[tP 1 m0]),(4975,[tN 0 (m2 0 2 2 1)])],
  .comb 5222 [(4644,[tP 1 m0]),(4975,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 5223 [(4965,[tP 1 m0]),(4975,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m1 0 2)])],
  .comb 5224 [(4966,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5225 [(4190,[tP 1 m0]),(4975,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 5226 [(3625,[tP 1 m0]),(4975,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 5227 [(5010,[tP 1 m0]),(4975,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 5228 [(5146,[tP 1 m0]),(4975,[tN 0 (m2 0 2 2 2)])],
  .comb 5229 [(5148,[tP 1 m0]),(4975,[tN 0 (m2 2 2 3 1)])],
  .comb 5230 [(5149,[tP 1 m0]),(4975,[tN 0 (m2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 5231 [(5150,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2)])],
  .comb 5232 [(4968,[tP 1 m0]),(4975,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5233 [(4648,[tP 1 m0]),(4975,[tN 0 (m1 0 1)])],
  .comb 5234 [(5151,[tP 1 m0]),(4975,[tN 0 (m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 5235 [(4969,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5236 [(4164,[tP 1 m0]),(4975,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5237 [(4650,[tP 1 m0]),(4975,[tN 0 (m3 0 2 2 2 3 1)])],
  .comb 5238 [(4971,[tP 1 m0]),(4975,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 5239 [(4972,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2)])],
  .comb 5240 [(5155,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2)])],
  .comb 5241 [(4652,[tP 1 m0]),(4975,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5242 [(4844,[tP 1 m0]),(4975,[tN 0 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 5243 [(4655,[tP 1 m0]),(4975,[tP 1 m0])],
  .divGuard 5244 5243 1,
  .comb 5245 [(4176,[tP 1 m0]),(4975,[tP 1 (m2 2 2 3 1)])],
  .comb 5246 [(4977,[tP 1 m0]),(4975,[tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 5247 [(4978,[tP 1 m0]),(4975,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5248 [(4178,[tP 1 m0]),(4975,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5249 [(4179,[tP 1 m0]),(4975,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 5250 [(2485,[tP 1 m0]),(4975,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 5251 [(4851,[tP 1 m0]),(4975,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5252 [(4979,[tP 1 m0]),(4975,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5253 [(3629,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 1)])],
  .comb 5254 [(3630,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 5255 [(3631,[tP 1 m0]),(4975,[tP 1 (m1 1 2)])],
  .comb 5256 [(3632,[tP 1 m0]),(4975,[tN 0 (m2 0 1 1 1)])],
  .comb 5257 [(4660,[tP 1 m0]),(4975,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5258 [(4661,[tP 1 m0]),(4975,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 5259 [(4854,[tP 1 m0]),(4975,[tP 1 (m2 0 1 1 1),tN 0 (m2 0 1 2 1)])],
  .divGuard 5260 5259 1,
  .comb 5261 [(4980,[tP 1 m0]),(4975,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 2 2 2 3 1)])],
  .comb 5262 [(4981,[tP 1 m0]),(4975,[tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 5263 [(4191,[tP 1 m0]),(4975,[tP 1 (m3 1 2 2 2 3 2)])],
  .comb 5264 [(3493,[tP 1 m0]),(4975,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 5265 [(3633,[tP 1 m0]),(4975,[tP 1 (m2 0 1 1 1)])],
  .comb 5266 [(3634,[tP 1 m0]),(4975,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 5267 [(4158,[tP 1 m0]),(4975,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 5268 [(4159,[tP 1 m0]),(4975,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5269 [(4161,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5270 [(4982,[tP 1 m0]),(4975,[tP 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 5271 [(3635,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 1)])],
  .comb 5272 [(3636,[tP 1 m0]),(4975,[tP 1 (m2 0 1 3 1)])],
  .comb 5273 [(4167,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2)])],
  .comb 5274 [(4856,[tP 1 m0]),(4975,[tN 0 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 5275 [(4983,[tP 1 m0]),(4975,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5276 [(4984,[tP 1 m0]),(4975,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 5277 [(5183,[tP 1 m0]),(4975,[tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5278 [(4668,[tP 1 m0]),(4975,[tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 5279 [(5030,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 2)])],
  .comb 5280 [(5093,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2)])],
  .comb 5281 [(5096,[tP 1 m0]),(4975,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5282 [(5097,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 5283 [(4986,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5284 [(5185,[tP 1 m0]),(4975,[tN 0 (m2 0 2 3 1)])],
  .comb 5285 [(4988,[tP 1 m0]),(4975,[tP 1 (m2 0 1 2 2)])],
  .comb 5286 [(3637,[tP 1 m0]),(4975,[tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 5287 [(3638,[tP 1 m0]),(4975,[tN 0 (m2 0 1 1 1)])],
  .comb 5288 [(3639,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 1)])],
  .comb 5289 [(5036,[tP 1 m0]),(4975,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 5290 [(4992,[tP 1 m0]),(4975,[tP 1 (m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 5291 [(5193,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5292 [(4993,[tP 1 m0]),(4975,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 5293 [(4156,[tP 1 m0]),(4975,[tP 1 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 5294 [(4680,[tP 1 m0]),(4975,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 5295 [(4165,[tP 1 m0]),(4975,[tP 1 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1)])],
  .comb 5296 [(4681,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 1)])],
  .comb 5297 [(4093,[tP 1 m0]),(4975,[tP 1 (m2 1 1 2 1)])],
  .comb 5298 [(4169,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 5299 [(4170,[tP 1 m0]),(4975,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 5300 [(4172,[tP 1 m0]),(4975,[tN 0 (m2 1 1 2 2)])],
  .comb 5301 [(2717,[tP 1 m0]),(4975,[tP 1 (m2 0 1 3 1)])],
  .comb 5302 [(2718,[tP 1 m0]),(4975,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 5303 [(3339,[tP 1 m0]),(4975,[tP 1 (m2 0 1 1 1)])],
  .comb 5304 [(3340,[tP 1 m0]),(4975,[tN 0 (m2 0 1 1 1)])],
  .comb 5305 [(3640,[tP 1 m0]),(4975,[tN 0 (m2 1 1 2 1)])],
  .comb 5306 [(4173,[tP 1 m0]),(4975,[tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 5307 [(3641,[tP 1 m0]),(4975,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5308 [(5000,[tP 1 m0]),(4975,[tP 1 (m2 0 1 1 1),tN 1 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])],
  .comb 5309 [(5203,[tP 1 m0]),(5288,[tP 1 (m2 0 2 1 2),tP 1 (m3 0 2 1 1 2 1),tN 0 (m2 0 1 1 3),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 5310 [(4817,[tP 1 m0]),(5288,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 5311 [(4296,[tP 1 m0]),(5288,[tN 0 (m2 1 1 2 1)])],
  .comb 5312 [(3345,[tP 1 m0]),(5288,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5313 [(5115,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5314 [(5117,[tP 1 m0]),(5288,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 5315 [(5244,[tP 1 m0]),(5288,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5316 [(5245,[tP 1 m0]),(5288,[tN 0 (m2 0 1 2 2)])],
  .comb 5317 [(3418,[tP 1 m0]),(5288,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5318 [(4605,[tP 1 m0]),(5288,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 5319 [(4828,[tP 1 m0]),(5288,[tP 1 (m3 0 1 1 1 2 1),tN 0 (m1 0 1)])],
  .comb 5320 [(4837,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 2 2 2)])],
  .comb 5321 [(4838,[tP 1 m0]),(5288,[tN 0 (m3 0 3 1 2 2 1),tN 0 (m2 0 2 1 2),tN 0 (m1 0 2),tP 1 (m2 0 1 1 1)])],
  .comb 5322 [(4836,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 2 2 2),tN 0 (m2 1 1 2 1),tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 5323 [(5215,[tP 1 m0]),(5288,[tN 0 (m2 0 2 3 1)])],
  .comb 5324 [(4303,[tP 1 m0]),(5288,[tP 1 (m2 0 1 2 1)])],
  .comb 5325 [(4437,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5326 [(5251,[tP 1 m0]),(5288,[tP 2 (m3 0 3 1 4 2 2),tP 2 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 5327 [(5222,[tP 1 m0]),(5288,[tN 0 (m2 0 2 1 1)])],
  .comb 5328 [(5140,[tP 1 m0]),(5288,[tP 1 (m2 0 2 2 1)])],
  .comb 5329 [(5220,[tP 1 m0]),(5288,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5330 [(5224,[tP 1 m0]),(5288,[tN 0 (m2 0 2 1 1),tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 5331 [(5173,[tP 1 m0]),(5288,[tN 1 (m3 0 4 1 1 2 1),tN 1 (m3 0 3 1 2 2 1),tN 0 (m3 0 3 1 1 2 2)])],
  .comb 5332 [(5225,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 2 3 2)])],
  .comb 5333 [(4835,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 3 2 1)])],
  .comb 5334 [(5227,[tP 1 m0]),(5288,[tP 1 (m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 5335 [(5229,[tP 1 m0]),(5288,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5336 [(5230,[tP 1 m0]),(5288,[tP 1 (m3 0 1 2 3 3 1)])],
  .comb 5337 [(5233,[tP 1 m0]),(5288,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5338 [(5232,[tP 1 m0]),(5288,[tN 0 (m4 0 3 1 3 2 1 3 1),tN 1 (m3 0 2 1 1 3 1),tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 5339 [(4842,[tP 1 m0]),(5288,[tP 1 (m3 0 1 1 3 2 1),tN 0 (m2 0 1 1 2)])],
  .comb 5340 [(4819,[tP 1 m0]),(5288,[tP 1 (m2 0 2 1 2),tN 0 (m1 1 2)])],
  .comb 5341 [(5156,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])],
  .comb 5342 [(4825,[tP 1 m0]),(5288,[tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 5343 [(5242,[tP 1 m0]),(5288,[tP 1 (m4 0 3 1 3 2 1 3 1)])],
  .comb 5344 [(5205,[tP 1 m0]),(5288,[tN 0 (m4 0 3 1 3 2 1 3 1),tN 0 (m3 0 2 1 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 5345 [(4849,[tP 1 m0]),(5288,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5346 [(5247,[tP 1 m0]),(5288,[tP 2 (m4 0 4 1 3 2 1 3 1),tP 2 (m3 0 3 1 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 5347 [(4976,[tP 1 m0]),(5288,[tP 1 (m4 0 3 1 3 2 1 3 2)])],
  .comb 5348 [(5246,[tP 1 m0]),(5288,[tP 2 (m4 0 3 1 4 2 1 3 1),tP 2 (m3 0 2 1 2 3 1)])],
  .comb 5349 [(5252,[tP 1 m0]),(5288,[tN 1 (m3 0 4 1 3 2 2),tN 1 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 1 2 3)])],
  .comb 5350 [(5250,[tP 1 m0]),(5288,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 5351 [(4829,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m1 0 2)])],
  .comb 5352 [(5253,[tP 1 m0]),(5288,[tP 1 (m1 0 2)])],
  .comb 5353 [(5254,[tP 1 m0]),(5288,[tN 0 (m1 0 2)])],
  .comb 5354 [(4832,[tP 1 m0]),(5288,[tP 1 (m2 0 2 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 5355 [(4833,[tP 1 m0]),(5288,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5356 [(5260,[tP 1 m0]),(5288,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5357 [(5261,[tP 1 m0]),(5288,[tP 2 (m3 0 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5358 [(5262,[tP 1 m0]),(5288,[tP 2 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 5359 [(5263,[tP 1 m0]),(5288,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 5360 [(4811,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 2 2 2)])],
  .comb 5361 [(5234,[tP 1 m0]),(5288,[tN 0 (m3 0 3 1 3 2 2),tN 1 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 5362 [(5065,[tP 1 m0]),(5288,[tN 0 (m3 0 1 1 2 2 2),tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 5363 [(5235,[tP 1 m0]),(5288,[tP 1 (m2 1 1 2 3)])],
  .comb 5364 [(4815,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 5365 [(4816,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5366 [(5268,[tP 1 m0]),(5288,[tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 5367 [(5271,[tP 1 m0]),(5288,[tN 0 (m1 3 2)])],
  .comb 5368 [(5272,[tP 1 m0]),(5288,[tP 1 (m1 2 2)])],
  .comb 5369 [(5275,[tP 1 m0]),(5288,[tP 2 (m4 0 4 1 3 2 2 3 1),tP 2 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5370 [(5274,[tP 1 m0]),(5288,[tP 1 (m4 0 3 1 3 2 3 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 5371 [(5270,[tP 1 m0]),(5288,[tP 2 (m4 0 3 1 4 2 2 3 1),tP 2 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 5372 [(5276,[tP 1 m0]),(5288,[tN 0 (m4 0 3 1 3 2 2 3 2),tN 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 5373 [(5277,[tP 1 m0]),(5288,[tP 1 (m4 0 3 1 3 2 3 3 1),tP 2 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5374 [(4860,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 3 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 5375 [(5095,[tP 1 m0]),(5288,[tP 1 (m3 0 3 1 2 2 2),tP 1 (m2 0 1 2 2)])],
  .comb 5376 [(5284,[tP 1 m0]),(5288,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5377 [(4822,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 1 2 1),tP 1 m0])],
  .comb 5378 [(5285,[tP 1 m0]),(5288,[tP 1 (m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 5379 [(4827,[tP 1 m0]),(5288,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5380 [(4989,[tP 1 m0]),(5288,[tN 1 (m4 0 3 1 4 2 2 3 2),tN 1 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5381 [(4990,[tP 1 m0]),(5288,[tN 1 (m4 0 4 1 3 2 2 3 2),tN 1 (m4 0 3 1 1 2 1 3 2),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 5382 [(4991,[tP 1 m0]),(5288,[tP 2 (m4 0 4 1 3 2 3 3 1),tP 2 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 5383 [(5290,[tP 1 m0]),(5288,[tN 1 (m3 0 4 1 2 2 2),tN 1 (m2 0 3 2 1),tP 1 (m2 0 1 2 3)])],
  .comb 5384 [(5292,[tP 1 m0]),(5288,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 5385 [(3614,[tP 1 m0]),(5288,[tN 0 (m3 0 1 1 1 2 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5386 [(4995,[tP 1 m0]),(5288,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 5387 [(5239,[tP 1 m0]),(5288,[tP 1 (m1 2 3)])],
  .comb 5388 [(4820,[tP 1 m0]),(5288,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5389 [(4821,[tP 1 m0]),(5288,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5390 [(5299,[tP 1 m0]),(5288,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 5391 [(5301,[tP 1 m0]),(5288,[tP 1 (m2 0 2 2 2)])],
  .comb 5392 [(5302,[tP 1 m0]),(5288,[tN 0 (m2 0 2 3 2)])],
  .comb 5393 [(4823,[tP 1 m0]),(5288,[tP 1 (m2 0 2 1 1)])],
  .comb 5394 [(4824,[tP 1 m0]),(5288,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 5395 [(4996,[tP 1 m0]),(5288,[tN 0 (m4 0 2 1 3 2 1 3 1),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5396 [(4997,[tP 1 m0]),(5288,[tN 0 (m4 0 3 1 2 2 1 3 1),tN 0 (m2 0 2 3 1)])],
  .comb 5397 [(4998,[tP 1 m0]),(5288,[tP 1 (m3 0 3 1 2 2 3),tP 1 (m2 0 2 2 2)])],
  .comb 5398 [(5306,[tP 1 m0]),(5288,[tP 1 (m2 0 3 3 1),tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 5399 [(4871,[tP 1 m0]),(5288,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m2 0 2 2 1),tN 0 (m2 0 1 2 2)])],
  .comb 5400 [(5307,[tP 1 m0]),(5288,[tP 1 (m1 1 1)])],
  .comb 5401 [(5200,[tP 1 m0]),(5288,[tN 0 (m2 0 3 2 1),tN 0 (m3 0 2 1 1 2 1),tN 0 (m2 0 2 2 2)])],
  .comb 5402 [(5308,[tP 1 m0]),(5288,[tN 0 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 5403 [(4803,[tP 1 m0]),(4746,[tP 1 (m1 0 1)])],
  .comb 5404 [(5131,[tP 1 m0]),(4746,[tN 0 (m2 1 1 3 1)])],
  .comb 5405 [(5132,[tP 1 m0]),(4746,[tP 1 (m2 0 1 1 1)])],
  .comb 5406 [(4737,[tP 1 m0]),(4746,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 5407 [(5280,[tP 1 m0]),(4746,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5408 [(3190,[tP 1 m0]),(4746,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5409 [(4738,[tP 1 m0]),(4746,[tN 0 (m2 0 1 2 1)])],
  .comb 5410 [(4739,[tP 1 m0]),(4746,[tP 1 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 5411 [(4732,[tP 1 m0]),(4746,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5412 [(4785,[tP 1 m0]),(4746,[tN 0 (m2 1 1 2 1)])],
  .comb 5413 [(5005,[tP 1 m0]),(4746,[tP 1 (m2 2 1 3 1)])],
  .comb 5414 [(4740,[tP 1 m0]),(4746,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 5415 [(3697,[tP 1 m0]),(4746,[tN 0 (m2 1 1 3 1)])],
  .comb 5416 [(5007,[tP 1 m0]),(4746,[tP 1 (m1 3 1)])],
  .comb 5417 [(4493,[tP 1 m0]),(4746,[tN 0 (m2 1 1 2 1)])],
  .comb 5418 [(5008,[tP 1 m0]),(4746,[tP 1 (m1 2 1),tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 5419 [(4494,[tP 1 m0]),(4746,[tP 1 (m1 1 1)])],
  .comb 5420 [(5216,[tP 1 m0]),(4746,[tN 0 (m2 1 2 3 1)])],
  .comb 5421 [(5328,[tP 1 m0]),(4746,[tP 1 (m2 0 1 1 2)])],
  .comb 5422 [(3554,[tP 1 m0]),(4746,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 5423 [(4736,[tP 1 m0]),(4746,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 5424 [(5009,[tP 1 m0]),(4746,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 5425 [(5145,[tP 1 m0]),(4746,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 5426 [(5228,[tP 1 m0]),(4746,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 5427 [(4743,[tP 1 m0]),(4746,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5428 [(5011,[tP 1 m0]),(4746,[tN 0 (m2 0 2 1 2)])],
  .comb 5429 [(4802,[tP 1 m0]),(4746,[tP 1 (m2 1 2 2 1)])],
  .comb 5430 [(4727,[tP 1 m0]),(4746,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 5431 [(5361,[tP 1 m0]),(4746,[tN 0 (m2 0 1 1 3)])],
  .comb 5432 [(5153,[tP 1 m0]),(4746,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5433 [(5154,[tP 1 m0]),(4746,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5434 [(5163,[tP 1 m0]),(4746,[tN 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 5435 [(5017,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5436 [(5020,[tP 1 m0]),(4746,[tN 0 (m1 1 1)])],
  .comb 5437 [(5165,[tP 1 m0]),(4746,[tP 1 (m3 1 2 2 1 3 2)])],
  .comb 5438 [(5166,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 5439 [(3117,[tP 1 m0]),(4746,[tP 1 (m1 1 1)])],
  .comb 5440 [(5021,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5441 [(5022,[tP 1 m0]),(4746,[tN 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5442 [(5023,[tP 1 m0]),(4746,[tP 2 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk11 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step11_ok : checkStepChunk bank (deg3Guards 1) stepChunk11 = true := by
  unfold stepChunk11 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
