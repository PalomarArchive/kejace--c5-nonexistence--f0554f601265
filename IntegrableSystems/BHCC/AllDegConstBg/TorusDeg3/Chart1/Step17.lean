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
  .comb 7057 [(6780,[tN 0 m0]),(3313,[tP 1 (m1 3 1)])],
  .divGuard 7058 7057 1,
  .comb 7059 [(6814,[tN 0 m0]),(3313,[tP 1 (m2 1 1 3 1)])],
  .comb 7060 [(4535,[tN 0 m0]),(3313,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .divGuard 7061 7060 1,
  .comb 7062 [(4538,[tN 0 m0]),(3313,[tP 1 (m1 2 1)])],
  .comb 7063 [(6825,[tN 0 m0]),(3313,[tN 1 (m2 0 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 7064 [(6827,[tN 0 m0]),(3313,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 7065 [(6786,[tN 0 m0]),(3313,[tN 1 (m2 0 1 3 1),tP 2 (m2 1 1 3 1)])],
  .comb 7066 [(6833,[tN 0 m0]),(3313,[tP 1 (m2 2 2 3 1)])],
  .divGuard 7067 7066 1,
  .comb 7068 [(5849,[tP 1 m0]),(2302,[tN 0 (m4 0 3 1 1 2 2 3 1),tP 1 (m3 0 3 2 3 3 1),tP 1 (m3 0 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 7069 [(5505,[tP 1 m0]),(2302,[tP 2 (m1 0 1)])],
  .divGuard 7070 7069 1,
  .comb 7071 [(5490,[tP 1 m0]),(2302,[tN 0 (m1 0 1)])],
  .divGuard 7072 7071 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 7073 [(7045,[tP 1 m0]),(2302,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 7074 [(7046,[tP 1 m0]),(2302,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 7075 [(6832,[tP 1 m0]),(2302,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 7076 [(5896,[tP 1 m0]),(2302,[tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 7077 [(7035,[tP 1 m0]),(2302,[tP 1 (m2 0 1 1 1)])],
  .comb 7078 [(6841,[tP 1 m0]),(2302,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 7079 [(7039,[tN 0 m0]),(7070,[tN 0 (m2 0 1 2 1)])],
  .divGuard 7080 7079 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 7081 [(6964,[tN 0 m0]),(7070,[tP 1 (m3 0 1 1 1 3 3)])],
  .comb 7082 [(7068,[tN 0 m0]),(7070,[tP 1 (m4 0 2 1 2 2 3 3 2),tP 1 (m3 0 2 1 2 2 3),tP 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 4 3 2),tN 0 (m3 0 2 1 1 2 4),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 7083 [(7044,[tN 0 m0]),(7070,[tP 1 (m1 1 1)])],
  .comb 7084 [(7076,[tN 0 m0]),(7070,[tN 0 (m4 0 1 1 1 2 3 3 3),tN 0 (m3 1 3 2 2 3 1),tN 0 (m3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 7085 [(7075,[tN 0 m0]),(7070,[tN 0 (m2 1 3 2 3),tN 0 (m2 1 2 2 4),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 7086 [(6965,[tN 0 m0]),(7070,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 7087 [(6970,[tN 0 m0]),(7070,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 7088 [(7073,[tN 0 m0]),(7070,[tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 7089 [(7074,[tN 0 m0]),(7070,[tN 0 (m2 1 3 2 2)])],
  .comb 7090 [(7048,[tN 0 m0]),(7070,[tP 1 (m4 0 2 1 1 2 1 3 3),tN 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m3 1 3 2 1 3 3)])],
  .comb 7091 [(7033,[tN 0 m0]),(7070,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 7092 [(7078,[tN 0 m0]),(7070,[tN 0 (m2 1 3 2 3),tN 0 (m2 1 2 2 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 7093 [(7083,[tP 1 m0]),(7080,[tP 1 (m2 2 1 3 1)])],
  .comb 7094 [(6896,[tP 1 m0]),(7080,[tP 1 (m2 0 1 2 1)])],
  .comb 7095 [(7090,[tP 1 m0]),(7080,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 7096 [(6829,[tP 1 m0]),(7080,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 7097 [(7036,[tP 1 m0]),(7080,[tN 0 (m2 1 1 2 1)])],
  .comb 7098 [(3559,[tN 0 m0]),(2908,[tN 0 (m1 2 1)])],
  .divGuard 7099 7098 1,
  .comb 7100 [(3564,[tN 0 (m1 1 1)]),(2908,[tP 1 (m1 1 2),tN 1 (m2 1 1 2 1),tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .divGuard 7101 7100 2,
  .comb 7102 [(3566,[tN 0 m0]),(2908,[tP 1 (m1 2 1)])],
  .comb 7103 [(3556,[tN 0 m0]),(2908,[tP 2 (m1 1 1),tN 1 (m1 2 1)])],
  .comb 7104 [(7025,[tN 0 m0]),(2908,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 7105 [(7026,[tN 0 m0]),(2908,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 7106 [(7028,[tN 0 m0]),(2908,[tN 0 (m1 2 4)])],
  .comb 7107 [(7031,[tN 0 m0]),(2908,[tN 0 (m3 1 2 2 2 3 2)])],
  .comb 7108 [(7032,[tN 0 m0]),(2908,[tP 1 (m2 1 2 2 1),tN 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .divGuard 7109 7108 1,
  .comb 7110 [(4415,[tN 0 m0]),(2908,[tN 0 (m2 0 1 2 1)])],
  .comb 7111 [(7091,[tN 0 m0]),(2908,[tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 7112 [(5673,[tN 0 (m1 1 1)]),(2908,[tP 1 (m1 1 1),tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 7113 [(7077,[tN 0 m0]),(2908,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 7114 [(7037,[tN 0 m0]),(2908,[tN 1 (m2 0 1 2 1),tP 1 (m2 0 1 3 1)])],
  .comb 7115 [(7038,[tN 0 m0]),(2908,[tP 1 (m3 0 2 2 3 3 1),tP 1 (m3 0 1 2 4 3 1)])],
  .comb 7116 [(7040,[tN 0 m0]),(2908,[tP 2 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 7117 [(7043,[tN 0 m0]),(2908,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 7118 [(7093,[tN 0 m0]),(2908,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 7119 [(7047,[tN 0 m0]),(2908,[tP 2 (m3 0 1 1 1 2 1)])],
  .comb 7120 [(7095,[tN 0 m0]),(2908,[tP 1 (m4 0 3 1 1 2 4 3 1),tN 0 (m4 0 2 1 2 2 4 3 1),tN 1 (m4 0 2 1 1 2 1 3 3),tP 1 (m3 0 2 2 4 3 3),tP 2 (m4 0 1 1 2 2 1 3 3),tN 0 (m4 0 1 1 1 2 4 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 7121 [(3619,[tN 0 (m1 0 1)]),(2689,[tN 0 (m1 2 1),tP 1 (m1 3 1)])],
  .comb 7122 [(3620,[tN 0 (m1 0 1)]),(2689,[tP 1 (m1 2 2),tN 1 (m2 2 1 3 1),tP 1 (m1 3 2)])],
  .divGuard 7123 7122 3,
  .comb 7124 [(3623,[tN 0 m0]),(2689,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 7125 [(7104,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 1 1 2 3 3)])],
  .comb 7126 [(6775,[tN 0 m0]),(2689,[tN 0 (m3 0 1 2 3 3 1)])],
  .comb 7127 [(7105,[tN 0 m0]),(2689,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m3 1 2 2 2 3 2)])],
  .comb 7128 [(6777,[tN 0 m0]),(2689,[tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 7129 [(6778,[tN 0 m0]),(2689,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 7130 [(6779,[tN 0 m0]),(2689,[tN 0 (m1 3 2),tP 1 m0])],
  .comb 7131 [(7058,[tN 0 m0]),(2689,[tP 1 (m2 1 2 3 2)])],
  .comb 7132 [(6781,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m3 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 7133 [(6782,[tN 0 m0]),(2689,[tN 0 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2),tN 0 (m3 1 1 2 1 3 2),tP 1 (m2 1 1 3 3)])],
  .comb 7134 [(6785,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 1 3 2 1 3 2)])],
  .comb 7135 [(6787,[tN 0 m0]),(2689,[tN 0 (m3 0 1 1 2 3 2),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 7136 [(6788,[tN 0 m0]),(2689,[tN 0 (m3 0 1 2 2 3 2),tP 1 (m3 0 1 2 1 3 3),tN 0 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 7137 [(6789,[tN 0 m0]),(2689,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 7138 [(6790,[tN 0 m0]),(2689,[tP 1 (m3 0 2 2 3 3 1),tN 1 (m2 2 1 3 1)])],
  .divGuard 7139 7138 0,
  .comb 7140 [(6791,[tN 0 m0]),(2689,[tN 0 (m3 0 2 2 1 3 3),tP 2 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .divGuard 7141 7140 0,
  .comb 7142 [(6792,[tN 0 m0]),(2689,[tN 0 (m2 0 2 3 3),tP 2 (m1 3 1)])],
  .divGuard 7143 7142 0,
  .comb 7144 [(6793,[tN 0 m0]),(2689,[tN 1 (m2 0 1 3 1),tP 1 (m2 1 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .divGuard 7145 7144 1,
  .comb 7146 [(6794,[tN 0 m0]),(2689,[tN 0 (m3 0 2 2 1 3 1),tP 1 (m2 0 2 3 2),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 7147 [(6795,[tN 0 m0]),(2689,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 7148 [(6796,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 3),tN 0 (m3 1 4 2 1 3 3),tP 2 (m3 1 2 2 1 3 1),tN 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 7149 [(6799,[tN 0 m0]),(2689,[tP 2 (m1 2 1)])],
  .divGuard 7150 7149 0,
  .comb 7151 [(6801,[tN 0 m0]),(2689,[tN 1 (m1 3 1)])],
  .divGuard 7152 7151 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .divGuard 7153 7152 4,
  .divGuard 7154 7153 5,
  .comb 7155 [(6802,[tN 0 m0]),(2689,[tN 0 (m2 1 2 3 3),tP 1 (m2 1 2 3 1)])],
  .comb 7156 [(6803,[tN 0 m0]),(2689,[tP 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 4 2 1 3 2),tN 0 (m2 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 7157 [(7053,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 7158 [(6996,[tN 0 m0]),(2689,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m2 1 2 3 3)])],
  .comb 7159 [(7056,[tN 0 m0]),(2689,[tN 0 (m3 0 1 2 1 3 1),tN 0 (m2 1 1 3 2)])],
  .comb 7160 [(7002,[tN 0 m0]),(2689,[tP 1 (m3 0 1 1 2 3 2),tN 0 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 7161 [(6808,[tN 0 m0]),(2689,[tN 0 (m3 1 1 2 1 3 3)])],
  .comb 7162 [(6809,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 1 2 2 3 1),tN 0 (m3 0 2 2 1 3 1)])],
  .comb 7163 [(6810,[tN 0 m0]),(2689,[tP 1 (m3 0 2 2 1 3 1),tN 1 (m2 2 1 3 1)])],
  .comb 7164 [(6811,[tN 0 m0]),(2689,[tN 0 (m3 0 2 2 1 3 1),tP 2 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 7165 [(6812,[tN 0 m0]),(2689,[tN 0 (m1 3 3),tP 1 (m1 3 1)])],
  .comb 7166 [(6813,[tN 0 m0]),(2689,[tP 1 (m1 3 3),tN 0 (m1 3 1)])],
  .comb 7167 [(7059,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 7168 [(6815,[tN 0 m0]),(2689,[tP 2 (m2 0 1 3 1),tN 0 (m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .divGuard 7169 7168 1,
  .comb 7170 [(6816,[tN 0 m0]),(2689,[tP 1 (m2 0 2 3 1),tN 1 (m1 3 1)])],
  .comb 7171 [(6817,[tN 0 m0]),(2689,[tP 1 (m3 0 1 1 2 3 3),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 7172 [(6818,[tN 0 m0]),(2689,[tP 1 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 7173 [(6819,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 7174 [(7020,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 7175 [(7018,[tN 0 m0]),(2689,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 7176 [(6822,[tN 0 m0]),(2689,[tN 0 (m2 2 1 3 3),tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 7177 [(6823,[tN 0 m0]),(2689,[tP 1 (m2 2 3 3 1),tN 0 (m1 3 2)])],
  .comb 7178 [(7019,[tN 0 m0]),(2689,[tN 0 (m3 0 1 1 2 3 2),tP 1 (m2 1 1 3 2)])],
  .comb 7179 [(7063,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 2 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 7180 [(7064,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 7181 [(6828,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 7182 [(7096,[tN 0 m0]),(2689,[tN 0 (m3 1 1 2 1 3 3)])],
  .comb 7183 [(7111,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 1 2 3 3 2),tN 0 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 1 4 2 2 3 2)])],
  .comb 7184 [(6831,[tN 0 m0]),(2689,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 2 2 1 3 3),tP 1 (m3 1 1 2 2 3 3),tP 1 (m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 7185 [(7067,[tN 0 m0]),(2689,[tP 1 (m3 1 2 2 1 3 3),tP 1 (m2 1 2 3 4)])],
  .comb 7186 [(6834,[tN 0 m0]),(2689,[tN 0 (m4 0 3 1 2 2 4 3 1),tN 0 (m4 0 2 1 3 2 3 3 2),tN 0 (m3 0 2 2 3 3 1),tN 0 (m3 0 1 1 3 3 2)])],
  .comb 7187 [(7023,[tN 0 m0]),(2689,[tP 1 (m3 0 3 2 1 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 1 1 2 3 3),tN 0 (m2 1 1 3 1)])],
  .comb 7188 [(7097,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 7189 [(6838,[tN 0 m0]),(2689,[tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 2 1 3 2 2 3 2),tN 0 (m3 0 2 2 2 3 1),tN 0 (m3 0 1 2 3 3 1)])],
  .comb 7190 [(6839,[tN 0 m0]),(2689,[tN 0 (m2 0 1 2 2),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 7191 [(7115,[tN 0 m0]),(2689,[tN 0 (m3 0 3 2 2 3 1),tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m3 0 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 7192 [(7092,[tN 0 m0]),(2689,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 7193 [(6842,[tN 0 m0]),(2689,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 1 2 3 2),tN 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 2),tN 0 (m2 1 3 3 2),tP 2 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 7194 [(6846,[tN 0 m0]),(2689,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 7195 [(7042,[tN 0 m0]),(2689,[tP 1 (m3 0 2 2 1 3 1),tP 1 (m3 0 1 1 1 3 2),tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 7196 [(6848,[tN 0 m0]),(2689,[tP 2 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .divGuard 7197 7196 0,
  .comb 7198 [(7117,[tN 0 m0]),(2689,[tN 0 (m3 1 3 2 1 3 3)])],
  .comb 7199 [(7081,[tN 0 m0]),(2689,[tN 1 (m2 2 1 3 2)])],
  .divGuard 7200 7199 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 7201 [(7118,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m3 1 1 2 1 3 3),tP 1 (m2 1 1 3 4)])],
  .comb 7202 [(6856,[tN 0 m0]),(2689,[tN 0 (m3 1 2 2 2 3 2),tN 0 (m2 1 2 3 4),tP 1 (m3 1 1 2 3 3 2)])],
  .comb 7203 [(6857,[tN 0 m0]),(2689,[tP 2 (m3 0 1 2 1 3 1),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 7204 [(6858,[tN 0 m0]),(2689,[tP 1 (m3 0 2 1 1 3 3),tN 1 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 7205 [(6800,[tN 0 m0]),(2689,[tN 0 (m3 0 1 2 1 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 7206 [(7089,[tN 0 m0]),(2689,[tP 1 (m3 1 3 2 1 3 3)])],
  .comb 7207 [(7119,[tN 0 m0]),(2689,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m3 1 3 2 2 3 2)])],
  .comb 7208 [(7094,[tN 0 m0]),(2689,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 7209 [(7120,[tN 0 m0]),(2689,[tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 1 3 4),tP 1 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 4 3 1),tN 1 (m4 0 2 1 2 2 1 3 4),tP 1 (m3 0 2 1 2 3 5),tN 0 (m3 0 2 2 4 3 3),tP 1 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 1 3 4),tN 1 (m3 0 1 1 3 3 5),tP 2 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 4 3 3),tN 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m2 1 4 3 5),tN 1 (m3 1 3 2 2 3 2),tP 2 (m3 1 2 2 2 3 3)])],
  .comb 7210 [(7203,[tN 0 m0]),(7197,[tN 0 (m2 0 1 3 1)])],
  .comb 7211 [(7150,[tN 0 m0]),(7197,[tP 1 (m1 1 1)])],
  .divGuard 7212 7211 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .divGuard 7213 7212 4,
  .divGuard 7214 7213 5,
  .comb 7215 [(7087,[tN 0 m0]),(7197,[tP 1 (m1 1 1)])],
  .comb 7216 [(7207,[tN 0 m0]),(7197,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 7217 [(7183,[tN 0 m0]),(7197,[tP 1 (m2 1 2 2 1)])],
  .comb 7218 [(7188,[tN 0 m0]),(7197,[tP 1 (m2 0 1 2 1)])],
  .comb 7219 [(7072,[tP 1 m0]),(7214,[tP 1 (m3 0 2 1 2 3 1),tP 1 (m3 0 1 1 1 2 1),tP 1 (m1 1 1)])],
  .comb 7220 [(7125,[tP 1 m0]),(7214,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 7221 [(7086,[tP 1 m0]),(7214,[tP 1 (m3 1 1 2 1 3 3)])],
  .comb 7222 [(7127,[tP 1 m0]),(7214,[tP 1 (m2 1 2 3 1)])],
  .comb 7223 [(7215,[tP 1 m0]),(7214,[tN 0 (m2 1 2 2 1),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 7224 [(5503,[tP 1 (m1 1 1)]),(7214,[tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 2 2 3 1),tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .divGuard 7225 7224 2,
  .comb 7226 [(7182,[tP 1 m0]),(7214,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 7227 [(7217,[tP 1 m0]),(7214,[tP 1 (m4 0 1 1 2 2 1 3 3),tN 0 (m2 1 3 2 2)])],
  .comb 7228 [(5483,[tP 1 m0]),(7214,[tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 7229 [(7084,[tP 1 (m1 1 1)]),(7214,[tN 0 (m4 0 2 1 4 2 2 3 4),tP 1 (m4 0 2 1 1 2 2 3 3),tN 0 (m4 0 1 1 3 2 3 3 3),tP 1 (m4 0 1 1 2 2 3 3 4),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 0 1 2 3 3 2),tP 1 (m3 1 4 2 2 3 2),tP 2 (m3 1 4 2 1 3 3)])],
  .comb 7230 [(7085,[tP 1 m0]),(7214,[tN 0 (m4 0 2 1 3 2 3 3 3),tN 0 (m4 0 2 1 2 2 4 3 3),tN 0 (m4 0 1 1 2 2 4 3 2),tN 0 (m4 0 1 1 1 2 5 3 2),tP 1 (m3 1 3 2 3 3 1),tP 1 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 4 3 1),tP 1 (m3 1 2 2 3 3 2),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 7231 [(7113,[tP 1 m0]),(7214,[tP 1 (m3 0 4 1 1 3 2),tP 1 (m3 0 3 1 2 3 2),tP 1 (m3 0 3 2 1 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 7232 [(7218,[tP 1 m0]),(7214,[tN 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 7233 [(4300,[tP 1 m0]),(7214,[tN 0 (m1 2 1)])],
  .comb 7234 [(7192,[tP 1 m0]),(7214,[tP 1 (m4 0 2 1 3 2 3 3 3),tP 1 (m4 0 2 1 2 2 4 3 3),tP 1 (m4 0 1 1 2 2 4 3 2),tP 1 (m4 0 1 1 1 2 5 3 2),tN 0 (m3 0 1 1 1 2 1),tN 0 (m3 1 3 2 3 3 1),tN 0 (m3 1 3 2 2 3 2),tN 0 (m3 1 2 2 4 3 1),tN 0 (m3 1 2 2 3 3 2)])],
  .comb 7235 [(7194,[tP 1 (m1 1 1)]),(7214,[tN 0 (m2 0 1 2 1)])],
  .comb 7236 [(6359,[tP 1 m0]),(7214,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 7237 [(7082,[tP 1 m0]),(7214,[tP 1 (m4 0 4 1 2 2 3 3 3),tN 0 (m4 0 4 1 1 2 4 3 3),tN 0 (m4 0 4 1 1 2 2 3 3),tP 1 (m4 0 3 1 1 2 4 3 2),tN 0 (m3 0 3 2 5 3 2),tN 0 (m3 0 3 2 3 3 2),tN 0 (m4 0 2 1 3 2 1 3 2),tN 0 (m4 0 2 1 2 2 3 3 3),tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 4 3 3),tP 1 (m4 0 2 1 1 2 4 3 1),tP 2 (m4 0 2 1 1 2 3 3 2),tP 2 (m4 0 2 1 1 2 2 3 1),tP 1 (m3 0 2 1 1 3 1),tN 0 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1),tP 1 (m2 0 1 2 1)])],
  .comb 7238 [(7201,[tP 1 m0]),(7214,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 2 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2),tN 1 (m2 1 1 3 1)])],
  .comb 7239 [(7210,[tP 1 m0]),(7214,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7240 [(7088,[tP 1 m0]),(7214,[tP 1 (m4 0 2 1 2 2 2 3 4),tN 0 (m4 0 2 1 1 2 2 3 3),tN 0 (m3 0 2 1 1 3 3),tP 1 (m4 0 1 1 1 2 3 3 3),tN 0 (m3 0 1 1 1 3 2),tN 0 (m3 0 1 2 3 3 2),tN 0 (m3 0 1 2 1 3 2),tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 7241 [(7206,[tP 1 m0]),(7214,[tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m3 0 2 1 2 3 2),tP 1 (m4 0 1 1 2 2 3 3 2),tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 3 2 2 3 1),tN 0 (m3 1 3 2 1 3 2)])],
  .comb 7242 [(7216,[tP 1 m0]),(7214,[tN 0 (m2 1 2 2 2)])],
  .comb 7243 [(7208,[tP 1 m0]),(7214,[tN 0 (m2 0 2 2 2)])],
  .comb 7244 [(7209,[tP 1 m0]),(7214,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 4),tP 1 (m3 0 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tP 2 (m4 0 1 1 2 2 1 3 4),tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 7245 [(7220,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tN 0 (m3 0 1 1 3 3 1)])],
  .comb 7246 [(7222,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7247 [(7106,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m2 1 1 2 3)])],
  .comb 7248 [(7029,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tP 1 (m2 2 1 3 1),tN 0 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 7249 [(7030,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tP 1 (m2 1 1 2 1),tN 0 (m2 1 1 3 1)])],
  .comb 7250 [(7227,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 7251 [(7107,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m3 1 3 2 1 3 2),tP 1 (m2 1 1 3 1)])],
  .comb 7252 [(4947,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tP 1 (m2 1 1 3 2),tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 7253 [(7226,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m2 0 1 3 2)])],
  .comb 7254 [(7184,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tP 1 (m2 0 1 3 1)])],
  .comb 7255 [(7228,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 7256 [(7230,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 7257 [(7231,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tN 0 (m3 0 2 1 4 3 1),tN 0 (m3 0 1 1 5 3 1)])],
  .comb 7258 [(7232,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tP 1 (m2 0 1 1 2)])],
  .comb 7259 [(7191,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 7260 [(7198,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tN 0 (m4 0 1 1 3 2 2 3 2),tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 7261 [(7238,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tP 1 (m3 0 1 1 3 3 1)])],
  .comb 7262 [(7241,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 7263 [(7242,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tP 1 (m2 0 1 1 2)])],
  .comb 7264 [(7243,[tN 0 (m1 1 2),tP 1 m0]),(7109,[tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 7265 [(7244,[tN 0 (m2 1 2 2 1),tP 1 (m1 2 1)]),(7109,[tN 0 (m4 0 3 1 2 2 4 3 1),tP 1 (m4 0 2 1 3 2 4 3 1),tP 2 (m3 0 2 1 3 3 3),tN 0 (m4 0 2 1 1 2 4 3 3),tN 1 (m3 0 1 1 4 3 3),tP 1 (m4 0 1 1 2 2 4 3 3)])],
  .comb 7266 [(7245,[tP 1 m0]),(7247,[tP 1 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 7267 [(7221,[tP 1 (m1 1 2),tN 0 m0]),(7247,[tN 0 (m2 0 1 3 1)])],
  .divGuard 7268 7267 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 7269 [(7223,[tP 1 (m1 1 2),tN 0 m0]),(7247,[tN 0 (m2 0 1 3 1)])],
  .comb 7270 [(7248,[tP 1 m0]),(7247,[tN 0 (m2 2 2 3 2),tP 1 (m1 2 2),tP 1 (m2 2 1 3 3),tN 1 (m2 2 1 3 1),tP 1 (m1 3 2)])],
  .comb 7271 [(7249,[tP 1 m0]),(7247,[tN 0 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 7272 [(7250,[tP 1 m0]),(7247,[tP 1 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 2 2 3 3 2),tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 7273 [(7251,[tP 1 m0]),(7247,[tN 0 (m3 1 1 2 1 3 2),tP 1 (m1 2 2)])],
  .comb 7274 [(7252,[tP 1 m0]),(7247,[tN 0 (m3 1 1 2 1 3 3),tP 1 (m2 2 3 3 2),tN 0 (m1 2 3),tP 1 (m2 2 1 3 2)])],
  .comb 7275 [(7253,[tP 1 m0]),(7247,[tP 1 (m3 0 1 2 1 3 3)])],
  .comb 7276 [(7112,[tP 1 (m1 1 2),tN 0 m0]),(7247,[tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 7277 [(7254,[tP 1 m0]),(7247,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 7278 [(7255,[tP 1 m0]),(7247,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 7279 [(7256,[tP 1 m0]),(7247,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7280 [(7034,[tP 1 (m1 1 2),tN 0 m0]),(7247,[tN 0 (m3 0 1 1 1 3 2),tN 0 (m2 0 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 7281 [(7257,[tP 1 m0]),(7247,[tP 1 (m4 0 2 1 4 2 1 3 2),tN 0 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 1 1 5 2 1 3 2),tN 0 (m4 0 1 1 4 2 2 3 2)])],
  .comb 7282 [(7258,[tP 1 m0]),(7247,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 7283 [(7114,[tP 1 (m1 1 2),tN 0 m0]),(7247,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 7284 [(7260,[tP 1 m0]),(7247,[tN 0 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 7285 [(7261,[tP 1 m0]),(7247,[tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 7286 [(7262,[tP 1 m0]),(7247,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 7287 [(7263,[tP 1 m0]),(7247,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 7288 [(7264,[tP 1 m0]),(7247,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 7289 [(7265,[tP 1 m0]),(7247,[tN 1 (m4 0 2 1 3 2 1 3 4),tP 2 (m4 0 2 1 2 2 2 3 4),tN 1 (m4 0 2 1 1 2 2 3 1),tP 2 (m4 0 1 1 4 2 1 3 4),tN 1 (m4 0 1 1 3 2 2 3 4),tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 7290 [(7266,[tP 1 m0]),(7219,[tN 1 (m3 1 6 2 1 3 2),tP 1 (m3 1 5 2 2 3 2),tP 2 (m3 1 4 2 1 3 2),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 3 2 1 3 3),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 7291 [(7288,[tP 1 m0]),(7219,[tP 2 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tN 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 7292 [(7274,[tP 1 (m1 0 1)]),(7219,[tP 2 (m3 1 4 2 1 3 3),tP 1 (m3 1 3 2 2 3 3),tN 0 (m3 1 3 2 1 3 4),tN 1 (m3 1 2 2 1 3 3),tN 0 (m3 1 1 2 2 3 3),tP 1 (m3 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 7293 [(7271,[tP 1 (m1 0 1)]),(7219,[tP 2 (m3 1 4 2 2 3 1),tN 1 (m3 1 4 2 1 3 2),tN 1 (m3 1 2 2 2 3 1),tP 2 (m3 1 2 2 1 3 2)])],
  .comb 7294 [(7272,[tP 1 m0]),(7219,[tN 1 (m3 1 6 2 2 3 2),tP 1 (m3 1 5 2 3 3 2),tP 2 (m3 1 4 2 2 3 2),tN 0 (m3 1 3 2 3 3 2)])],
  .comb 7295 [(7278,[tP 1 m0]),(7219,[tN 1 (m3 1 4 2 1 3 2),tN 0 (m3 1 3 2 1 3 3),tP 2 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 7296 [(7229,[tP 1 m0]),(7219,[tP 1 (m3 1 4 2 2 3 3),tP 2 (m3 1 3 2 3 3 3),tN 0 (m3 1 3 2 3 3 1),tP 1 (m3 1 3 2 2 3 4),tN 1 (m3 1 3 2 2 3 2),tN 1 (m3 1 3 2 1 3 5)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 7297 [(7279,[tP 1 m0]),(7219,[tN 0 (m3 1 5 2 3 3 2),tN 2 (m3 1 4 2 4 3 2),tP 1 (m2 1 4 2 4),tP 1 (m3 1 4 2 3 3 1),tP 1 (m3 1 4 2 2 3 4),tN 1 (m3 1 4 2 1 3 1),tN 1 (m3 1 3 2 5 3 2),tP 1 (m2 1 3 2 5),tP 1 (m3 1 3 2 4 3 1),tP 1 (m3 1 3 2 3 3 4),tP 1 (m3 1 3 2 3 3 2),tN 0 (m3 1 3 2 2 3 1),tP 3 (m3 1 2 2 4 3 2),tN 0 (m2 1 2 2 4),tN 0 (m3 1 2 2 3 3 1),tN 0 (m3 1 2 2 2 3 4),tP 2 (m3 1 2 2 1 3 1),tP 2 (m3 1 1 2 5 3 2),tN 0 (m2 1 1 2 5),tN 0 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 4),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 7298 [(7280,[tP 1 m0]),(7219,[tP 1 (m2 1 4 3 2),tP 1 (m2 1 3 3 3),tN 0 (m2 1 2 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 7299 [(7281,[tP 1 m0]),(7219,[tN 1 (m4 0 1 1 7 2 1 3 2),tP 1 (m4 0 1 1 6 2 2 3 2),tP 2 (m4 0 1 1 5 2 1 3 2),tN 0 (m4 0 1 1 4 2 2 3 2),tN 1 (m3 1 8 2 1 3 2),tP 1 (m3 1 7 2 2 3 2),tP 2 (m3 1 6 2 1 3 2),tN 0 (m3 1 5 2 2 3 2),tP 1 (m3 1 3 2 1 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 7300 [(7282,[tP 1 m0]),(7219,[tP 2 (m3 1 5 2 1 3 1),tP 1 (m3 1 4 2 2 3 1),tN 1 (m3 1 3 2 1 3 1),tN 0 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 7301 [(7234,[tP 1 m0]),(7219,[tN 0 (m3 1 3 2 3 3 2),tN 2 (m3 1 2 2 4 3 2),tP 1 (m2 1 2 2 4),tP 1 (m3 1 2 2 3 3 1),tP 1 (m3 1 2 2 2 3 4),tN 1 (m3 1 1 2 5 3 2),tP 1 (m2 1 1 2 5),tP 1 (m3 1 1 2 4 3 1),tP 1 (m3 1 1 2 3 3 4)])],
  .comb 7302 [(7284,[tP 1 m0]),(7219,[tP 1 (m3 1 5 2 1 3 2),tN 0 (m3 1 3 2 1 3 2)])],
  .comb 7303 [(7237,[tP 1 m0]),(7219,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 4 3 2),tP 1 (m3 0 2 1 1 2 4),tN 0 (m4 0 2 1 1 2 3 3 3),tP 2 (m4 0 2 1 1 2 3 3 1),tP 2 (m4 0 2 1 1 2 2 3 4),tP 1 (m4 0 2 1 1 2 1 3 1),tP 2 (m3 0 2 2 5 3 2),tN 0 (m2 0 2 2 5),tP 1 (m3 0 2 2 4 3 3),tN 0 (m3 0 2 2 4 3 1),tN 1 (m3 0 2 2 3 3 4),tP 3 (m3 0 2 2 3 3 2),tN 0 (m2 0 2 2 3),tN 1 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 4)])],
  .comb 7304 [(7285,[tP 1 m0]),(7219,[tP 2 (m3 1 6 2 1 3 2),tN 0 (m3 1 5 2 2 3 2),tN 1 (m3 1 4 2 1 3 2),tP 1 (m3 1 3 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 7305 [(7276,[tP 1 (m1 0 1)]),(7219,[tN 0 (m3 1 4 2 1 3 1),tN 0 (m2 1 4 3 2),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 7306 [(7277,[tP 1 m0]),(7219,[tP 1 (m3 1 3 2 1 3 2),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 7307 [(7240,[tP 1 m0]),(7219,[tN 0 (m3 1 2 2 2 3 3),tN 1 (m3 1 1 2 3 3 3),tP 1 (m3 1 1 2 3 3 1),tP 2 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 5),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 7308 [(7286,[tP 1 m0]),(7219,[tP 1 (m3 1 5 2 3 3 2),tN 1 (m3 1 5 2 1 3 2),tP 2 (m3 1 4 2 4 3 2),tN 0 (m2 1 4 2 4),tN 1 (m3 1 4 2 3 3 1),tN 0 (m3 1 4 2 2 3 4),tN 0 (m3 1 3 2 3 3 2),tP 2 (m3 1 3 2 1 3 2),tN 1 (m3 1 2 2 4 3 2),tP 1 (m2 1 2 2 4),tP 2 (m3 1 2 2 3 3 1),tP 1 (m3 1 2 2 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 7309 [(7287,[tP 1 m0]),(7219,[tP 2 (m3 1 5 2 1 3 1),tN 1 (m3 1 3 2 1 3 1)])],
  .comb 7310 [(7289,[tP 1 m0]),(7219,[tP 4 (m4 0 1 1 6 2 1 3 4),tN 1 (m4 0 1 1 5 2 2 3 4),tN 3 (m4 0 1 1 4 2 1 3 4),tP 2 (m4 0 1 1 3 2 2 3 4),tN 3 (m3 1 7 2 1 3 4),tP 2 (m3 1 6 2 2 3 4),tP 4 (m3 1 5 2 1 3 4),tN 1 (m3 1 4 2 2 3 4)])],
  .comb 7311 [(7052,[tP 1 (m1 2 1)]),(7061,[tN 0 (m1 0 1),tP 1 (m1 1 1)])],
  .comb 7312 [(7290,[tP 1 m0]),(7061,[tP 1 (m4 0 3 1 4 2 1 3 3),tN 0 (m4 0 3 1 2 2 1 3 3),tP 1 (m3 0 2 1 5 3 4),tN 1 (m4 0 2 1 3 2 1 3 1),tN 0 (m3 0 2 1 3 3 4),tP 2 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 1 1 6 3 4),tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m3 0 1 1 4 3 4),tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 7313 [(7126,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 7314 [(7246,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 1 1 5 2 1 3 3),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 1 6 2 1 3 3),tN 0 (m3 1 4 2 1 3 3)])],
  .comb 7315 [(7128,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 2 1 2 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 3 2 1 3 3),tN 0 (m4 0 1 1 2 2 2 3 3),tP 1 (m3 1 4 2 1 3 3),tP 1 (m3 1 3 2 2 3 3),tN 0 (m2 1 1 3 1)])],
  .comb 7316 [(7129,[tP 1 m0]),(7061,[tN 0 (m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 7317 [(7269,[tP 1 m0]),(7061,[tP 1 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 7318 [(7130,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 1 1 1 3 3),tP 1 (m2 1 2 3 3),tN 0 (m2 1 2 3 1)])],
  .comb 7319 [(7131,[tP 1 (m1 2 1)]),(7061,[tP 1 (m3 0 1 1 3 3 3),tN 0 (m2 1 4 3 3),tP 1 (m1 3 1)])],
  .comb 7320 [(4531,[tP 1 m0]),(7061,[tP 1 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 7321 [(7132,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 2 1 3 2 2 3 3),tN 0 (m4 0 2 1 3 2 1 3 4),tP 1 (m3 0 2 1 2 3 2),tN 0 (m2 0 2 3 2),tP 2 (m4 0 1 1 4 2 1 3 4),tN 1 (m3 0 1 1 3 3 2),tP 2 (m3 0 1 1 1 3 2),tN 0 (m3 1 5 2 1 3 4),tP 1 (m2 1 4 3 2),tN 0 (m2 1 2 3 2)])],
  .comb 7322 [(4539,[tP 1 (m1 2 1)]),(7061,[tN 0 (m1 1 2)])],
  .comb 7323 [(4563,[tP 1 m0]),(7061,[tP 1 (m2 0 2 1 1),tN 0 (m1 0 1),tN 0 (m1 1 3),tP 1 (m1 1 1)])],
  .comb 7324 [(7133,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m3 0 1 1 2 3 4),tP 1 (m3 1 3 2 1 3 3),tN 0 (m2 1 3 3 4),tN 0 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 7325 [(6783,[tP 1 (m1 2 1)]),(7061,[tN 0 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 7326 [(4249,[tP 1 m0]),(7061,[tP 1 (m2 1 2 2 1),tN 0 (m2 1 1 2 2)])],
  .comb 7327 [(6784,[tP 1 (m1 2 1)]),(7061,[tN 0 (m2 1 2 3 2),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 7328 [(7134,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 2 1 3 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 3),tP 1 (m3 0 2 1 2 3 1),tN 0 (m2 0 2 3 1),tP 2 (m4 0 1 1 4 2 1 3 3),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 5 2 1 3 3),tN 0 (m2 1 4 3 1),tN 0 (m3 1 3 2 1 3 1),tP 1 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 7329 [(7065,[tP 1 (m1 2 1)]),(7061,[tN 1 (m3 0 3 1 1 3 1),tP 1 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m2 0 2 3 1),tP 2 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m2 1 4 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 7330 [(7135,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 2 1 3 3 3),tP 1 (m3 0 1 1 4 3 3),tP 1 (m4 0 1 1 2 2 2 3 3),tN 0 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 3 2 2 3 3)])],
  .comb 7331 [(7136,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 1 2 1 3 3),tP 1 (m3 0 2 1 1 3 4),tN 0 (m3 0 1 1 2 3 4),tP 1 (m2 1 3 3 4),tN 0 (m2 1 1 3 2)])],
  .comb 7332 [(7137,[tP 1 m0]),(7061,[tP 1 (m3 0 1 1 2 3 3),tN 0 (m2 1 3 3 3),tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 7333 [(7139,[tP 1 m0]),(7061,[tP 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m2 1 1 3 2)])],
  .comb 7334 [(7141,[tP 1 m0]),(7061,[tN 0 (m3 0 2 1 1 3 4),tP 1 (m2 1 1 3 2)])],
  .comb 7335 [(7143,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 2 1 1 3 4),tP 1 (m3 0 1 1 2 3 4)])],
  .comb 7336 [(7145,[tP 1 (m1 2 1)]),(7061,[tN 0 (m2 0 2 3 2),tP 1 (m3 0 1 1 3 3 4),tP 1 (m3 0 1 1 1 3 2),tN 0 (m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 7337 [(7146,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 1 2 1 3 2),tP 1 (m3 0 3 1 1 3 3),tN 1 (m3 0 2 1 2 3 3),tP 1 (m3 0 1 1 3 3 3),tP 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 7338 [(7147,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])],
  .comb 7339 [(7148,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 3 2 2 3 3),tN 0 (m4 0 2 1 4 2 2 3 3),tP 1 (m4 0 2 1 4 2 1 3 4),tN 0 (m3 0 2 1 3 3 2),tP 1 (m3 0 2 1 1 3 2),tN 1 (m4 0 1 1 5 2 1 3 4),tP 2 (m3 0 1 1 4 3 2),tP 2 (m4 0 1 1 3 2 1 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 1 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 6 2 1 3 4),tN 0 (m2 1 5 3 2),tN 1 (m3 1 4 2 1 3 2),tP 2 (m3 1 3 2 2 3 2),tP 1 (m2 1 3 3 2),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 7340 [(7205,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 1 1 2 3 4),tP 1 (m2 1 3 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 7341 [(7155,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 1 1 3 3 4),tP 1 (m3 0 1 1 3 3 2),tP 1 (m2 1 4 3 4),tN 0 (m2 1 4 3 2)])],
  .comb 7342 [(7156,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 2 1 4 2 2 3 2),tN 0 (m4 0 2 1 3 2 1 3 2),tP 1 (m4 0 1 1 5 2 1 3 3),tN 0 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 4 3 1),tP 2 (m3 0 1 1 2 3 1),tN 0 (m2 0 1 3 1),tN 0 (m3 1 6 2 1 3 3),tP 1 (m2 1 5 3 3),tP 1 (m2 1 5 3 1),tN 1 (m2 1 3 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 7343 [(7157,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 3 2 1 3 2),tN 1 (m3 0 2 1 2 3 1),tP 1 (m2 0 2 3 1),tN 0 (m4 0 1 1 3 2 1 3 2),tP 1 (m3 0 1 1 3 3 1),tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 7344 [(7158,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m3 0 1 1 3 3 4),tP 1 (m2 1 4 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 7345 [(7159,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m3 0 1 1 2 3 3),tP 1 (m2 1 3 3 3)])],
  .comb 7346 [(7160,[tP 1 (m1 2 1)]),(7061,[tP 1 (m3 0 2 1 3 3 3),tN 0 (m3 0 1 1 4 3 3),tN 0 (m3 0 1 1 2 3 3),tP 1 (m2 1 3 3 3)])],
  .comb 7347 [(7161,[tP 1 m0]),(7061,[tN 0 (m3 0 1 1 2 3 4),tP 1 (m2 1 3 3 4),tN 0 (m2 1 1 3 2)])],
  .comb 7348 [(7162,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 1 3 1),tP 1 (m2 1 4 3 1),tN 0 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 7349 [(7163,[tP 1 m0]),(7061,[tP 1 (m3 0 3 1 1 3 2),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 7350 [(7164,[tP 1 m0]),(7061,[tN 0 (m3 0 3 1 1 3 2),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7351 [(7165,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 1 1 1 3 4),tP 1 (m3 0 1 1 1 3 2),tP 1 (m2 1 2 3 4),tN 0 (m2 1 2 3 2)])],
  .comb 7352 [(7166,[tP 1 (m1 2 1)]),(7061,[tP 1 (m3 0 1 1 1 3 4),tN 0 (m2 1 2 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 7353 [(7167,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 3 2 1 3 2),tN 0 (m3 0 2 1 2 3 1),tP 1 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 7354 [(7062,[tP 1 m0]),(7061,[tP 2 (m2 0 1 1 2),tN 0 (m1 0 1),tN 0 (m1 1 3)])],
  .divGuard 7355 7354 4,
  .divGuard 7356 7355 5
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 7357 [(7170,[tP 1 (m1 2 1)]),(7061,[tP 1 (m3 0 3 1 1 3 2),tN 0 (m3 0 2 1 2 3 2)])],
  .comb 7358 [(7169,[tP 1 (m1 2 1)]),(7061,[tP 1 (m2 0 2 3 2),tN 0 (m3 0 1 1 3 3 2),tN 0 (m3 0 1 1 1 3 2),tP 1 (m2 1 4 3 2)])],
  .comb 7359 [(7171,[tP 1 (m1 2 1)]),(7061,[tP 1 (m3 0 2 1 3 3 4),tN 0 (m3 0 1 1 4 3 4),tN 0 (m4 0 1 1 2 2 2 3 2),tP 1 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 3 2 2 3 2)])],
  .comb 7360 [(7173,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 2 2 2 3 2),tN 0 (m3 0 2 1 2 3 1),tP 2 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1),tN 1 (m3 0 1 1 1 3 1),tN 0 (m2 1 4 3 1),tP 1 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 7361 [(7174,[tP 1 m0]),(7061,[tN 0 (m4 0 3 1 2 2 1 3 3),tP 1 (m3 0 3 1 2 3 4),tN 0 (m3 0 2 1 3 3 4),tP 1 (m3 0 1 1 4 3 4),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 7362 [(7175,[tP 1 m0]),(7061,[tP 1 (m3 0 2 1 3 3 3),tN 0 (m3 0 1 1 4 3 3),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 7363 [(7176,[tP 1 m0]),(7061,[tN 0 (m3 0 1 1 1 3 4),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 7364 [(7177,[tP 1 m0]),(7061,[tP 1 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 7365 [(7172,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 1 2 2 3 2),tN 0 (m4 0 3 1 1 2 1 3 3),tP 2 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3),tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 0 1 3 1),tP 1 (m2 1 3 3 1)])],
  .comb 7366 [(7178,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 2 1 3 3 3),tP 1 (m3 0 1 1 4 3 3),tP 1 (m3 0 1 1 2 3 3),tN 0 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 1 3 3 3)])],
  .comb 7367 [(7179,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 2 2 2 3 2),tP 2 (m3 0 3 1 1 3 1),tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1),tN 1 (m2 0 2 3 1),tN 1 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 1 1 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 7368 [(6826,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 1 1 1 3 2),tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 7369 [(7180,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 2 2 2 3 2),tN 0 (m3 0 2 1 2 3 1),tP 1 (m2 0 2 3 1),tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 1 1 3 1),tP 1 (m2 1 4 3 1)])],
  .comb 7370 [(7181,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 3 2 1 3 4),tP 1 (m3 0 2 1 2 3 2),tN 0 (m2 0 2 3 2),tP 1 (m4 0 1 1 4 2 1 3 4),tN 0 (m3 0 1 1 3 3 2)])],
  .comb 7371 [(7275,[tP 1 m0]),(7061,[tP 1 (m3 0 1 1 4 3 4),tN 0 (m3 0 1 1 2 3 4),tN 0 (m2 1 5 3 4),tP 1 (m2 1 3 3 4)])],
  .comb 7372 [(7294,[tP 1 m0]),(7061,[tP 1 (m4 0 3 1 4 2 2 3 3),tN 0 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 6 2 2 3 2),tN 0 (m4 0 2 1 6 2 1 3 1),tP 1 (m4 0 2 1 5 2 1 3 4),tP 1 (m4 0 2 1 4 2 2 3 2),tP 1 (m4 0 2 1 4 2 1 3 1),tN 0 (m4 0 2 1 3 2 2 3 1),tN 0 (m4 0 2 1 3 2 1 3 4),tP 1 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 7 2 1 3 3),tN 0 (m4 0 1 1 6 2 1 3 4),tP 1 (m4 0 1 1 5 2 1 3 3),tP 2 (m4 0 1 1 4 2 2 3 1),tP 1 (m4 0 1 1 4 2 1 3 4),tN 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m3 1 8 2 1 3 3),tP 1 (m2 1 7 3 1),tN 0 (m3 1 6 2 1 3 3),tP 1 (m3 1 6 2 1 3 1),tN 0 (m2 1 5 3 1),tN 0 (m3 1 4 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 7373 [(7306,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 4 2 1 3 3),tP 1 (m4 0 2 1 2 2 1 3 3),tN 0 (m3 0 1 1 5 3 4),tN 0 (m4 0 1 1 4 2 1 3 4),tN 0 (m3 0 1 1 4 3 5),tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m3 0 1 1 3 3 4),tP 1 (m4 0 1 1 2 2 1 3 4),tP 1 (m3 0 1 1 2 3 5),tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m2 1 6 3 4),tP 1 (m3 1 5 2 1 3 4),tP 1 (m2 1 5 3 5),tN 0 (m3 1 4 2 1 3 1),tN 0 (m2 1 4 3 4),tN 0 (m3 1 3 2 1 3 4),tN 0 (m2 1 3 3 5),tN 0 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 7374 [(7185,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 1 1 3 2 1 3 4),tP 1 (m3 0 1 1 3 3 5),tN 0 (m3 1 4 2 1 3 4),tN 0 (m2 1 4 3 5),tP 1 (m2 2 2 3 1)])],
  .comb 7375 [(7298,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 6 2 1 3 1),tN 0 (m4 0 2 1 5 2 1 3 2),tP 1 (m4 0 2 1 4 2 1 3 1),tP 1 (m4 0 2 1 3 2 1 3 2)])],
  .comb 7376 [(7186,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 4 1 3 2 4 3 2),tN 0 (m4 0 3 1 4 2 3 3 3),tP 1 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 1 2 3 3 2),tN 0 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 5 2 3 3 3),tN 0 (m4 0 2 1 4 2 2 3 1),tN 0 (m3 0 2 1 4 3 3),tP 1 (m3 0 1 1 5 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 7377 [(6835,[tP 1 (m1 2 1)]),(7061,[tN 0 (m3 0 1 1 1 3 2),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 7378 [(7187,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 4 1 1 2 1 3 3),tP 1 (m4 0 3 1 2 2 1 3 3),tP 1 (m3 0 2 1 3 3 4),tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 4 3 4),tN 0 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m2 1 3 3 2)])],
  .comb 7379 [(7300,[tP 1 m0]),(7061,[tN 0 (m4 0 3 1 4 2 2 3 2),tN 0 (m4 0 3 1 4 2 1 3 1),tP 1 (m3 0 3 1 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 2 2 1 3 1),tN 0 (m3 0 3 1 1 3 1),tN 0 (m4 0 2 1 5 2 1 3 3),tP 1 (m4 0 2 1 3 2 1 3 3),tP 1 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 6 2 1 3 3),tN 0 (m3 0 1 1 5 3 3),tN 0 (m4 0 1 1 4 2 1 3 3),tP 1 (m3 0 1 1 3 3 3),tP 1 (m2 1 6 3 3),tN 0 (m2 1 6 3 1),tN 0 (m2 1 4 3 3),tP 1 (m2 1 4 3 1)])],
  .comb 7380 [(7189,[tP 1 m0]),(7061,[tN 0 (m4 0 4 1 3 2 2 3 2),tN 0 (m4 0 3 1 4 2 1 3 3),tP 1 (m3 0 3 1 3 3 1),tN 0 (m4 0 3 1 1 2 1 3 2),tP 1 (m4 0 2 1 5 2 1 3 3),tN 0 (m3 0 2 1 4 3 1),tP 1 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 7381 [(7233,[tP 1 m0]),(7061,[tN 0 (m2 1 3 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .divGuard 7382 7381 2,
  .comb 7383 [(7283,[tP 1 m0]),(7061,[tN 0 (m4 0 4 1 4 2 1 3 1),tP 1 (m4 0 4 1 2 2 1 3 1),tN 0 (m4 0 3 1 5 2 1 3 1),tN 0 (m4 0 3 1 4 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 1),tP 1 (m4 0 3 1 2 2 2 3 1),tP 1 (m3 0 2 1 3 3 1),tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 4 3 1),tP 1 (m4 0 1 1 3 2 1 3 1),tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7384 [(7190,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 7385 [(7259,[tP 1 m0]),(7061,[tP 1 (m4 0 4 1 3 2 1 3 2),tN 0 (m4 0 4 1 1 2 1 3 2),tP 1 (m4 0 3 1 4 2 1 3 2),tP 1 (m4 0 3 1 3 2 2 3 2),tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 2 3 2),tP 1 (m3 0 2 1 5 3 3),tN 0 (m3 0 2 1 3 3 3),tN 0 (m3 0 2 1 3 3 1),tP 1 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 6 3 3),tP 1 (m3 0 1 1 4 3 3),tN 0 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 7386 [(7301,[tP 1 m0]),(7061,[tN 0 (m2 1 3 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 7387 [(7193,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 2 1 3 2 1 3 2),tP 1 (m3 0 2 1 3 3 3),tN 1 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 2 1 1 2 2 3 3),tN 1 (m3 0 1 1 4 3 3),tP 4 (m4 0 1 1 3 2 1 3 3),tN 1 (m4 0 1 1 2 2 2 3 3),tP 1 (m3 0 1 1 2 3 1),tN 0 (m2 0 1 3 1),tP 1 (m2 1 5 3 3),tN 1 (m3 1 4 2 1 3 3),tP 1 (m3 1 3 2 2 3 3),tN 0 (m2 1 3 3 1),tP 1 (m2 1 1 3 1)])],
  .comb 7388 [(7195,[tP 1 (m1 2 1)]),(7061,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 1 (m3 0 2 1 2 3 3),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 1 1 3 3 3),tN 0 (m4 0 1 1 2 2 1 3 3),tP 1 (m3 1 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 7389 [(7235,[tP 1 m0]),(7061,[tN 0 (m4 0 1 1 3 2 1 3 2)])],
  .comb 7390 [(7302,[tP 1 m0]),(7061,[tP 1 (m4 0 1 1 6 2 1 3 4),tN 0 (m4 0 1 1 4 2 1 3 4),tN 0 (m3 1 7 2 1 3 4),tP 1 (m3 1 5 2 1 3 4)])],
  .comb 7391 [(7202,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 1 1 3 2 2 3 3),tN 0 (m3 0 1 1 3 3 5),tP 1 (m4 0 1 1 2 2 3 3 3),tP 1 (m3 1 4 2 2 3 3),tP 1 (m2 1 4 3 5),tN 0 (m3 1 3 2 3 3 3),tN 0 (m2 1 2 3 3),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 7392 [(7304,[tP 1 (m1 2 1)]),(7061,[tN 0 (m4 0 3 1 4 2 2 3 3),tP 1 (m4 0 3 1 2 2 2 3 3),tN 0 (m4 0 2 1 5 2 1 3 4),tP 2 (m4 0 2 1 3 2 2 3 1),tP 1 (m4 0 2 1 3 2 1 3 4),tN 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 6 2 1 3 4),tN 0 (m4 0 1 1 4 2 2 3 1),tN 0 (m3 0 1 1 4 3 5),tP 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 4),tP 1 (m3 0 1 1 2 3 5),tN 0 (m3 1 5 2 1 3 4),tP 1 (m2 1 5 3 5),tP 1 (m3 1 3 2 1 3 4),tN 0 (m2 1 3 3 5)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 7393 [(7204,[tP 1 (m1 2 1)]),(7061,[tP 1 (m3 0 3 1 2 3 4),tN 0 (m3 0 2 1 3 3 4)])],
  .comb 7394 [(7116,[tP 1 m0]),(7061,[tP 1 (m4 0 3 1 3 2 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 7395 [(7307,[tP 1 m0]),(7061,[tN 0 (m2 1 3 3 2),tN 0 (m3 1 2 2 1 3 2)])],
  .comb 7396 [(7308,[tP 1 m0]),(7061,[tN 0 (m4 0 1 1 6 2 1 3 4),tP 1 (m4 0 1 1 4 2 1 3 4),tP 1 (m3 1 7 2 1 3 4),tP 1 (m3 1 6 2 1 3 1),tP 1 (m3 1 5 2 2 3 1),tN 0 (m3 1 5 2 1 3 4),tN 0 (m3 1 5 2 1 3 2),tN 0 (m3 1 4 2 1 3 1),tN 0 (m3 1 3 2 2 3 1),tP 1 (m3 1 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 7397 [(7309,[tP 1 m0]),(7061,[tN 0 (m4 0 2 1 5 2 2 3 2),tN 0 (m4 0 2 1 5 2 1 3 1),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 3 2 1 3 1),tN 0 (m4 0 1 1 6 2 1 3 3),tP 1 (m4 0 1 1 4 2 1 3 3),tP 1 (m3 1 7 2 1 3 3),tP 1 (m2 1 6 3 1),tN 0 (m3 1 5 2 1 3 3),tP 1 (m3 1 5 2 1 3 1),tN 0 (m2 1 4 3 1),tN 0 (m3 1 3 2 1 3 1)])],
  .comb 7398 [(7291,[tP 1 m0]),(7061,[tN 0 (m4 0 3 1 5 2 1 3 2),tP 1 (m4 0 3 1 3 2 1 3 2),tN 0 (m3 0 2 1 6 3 3),tN 1 (m3 0 2 1 4 3 1),tP 1 (m3 0 2 1 2 3 3),tP 2 (m3 0 2 1 2 3 1),tP 1 (m3 0 1 1 7 3 3),tN 0 (m3 0 1 1 3 3 3)])],
  .comb 7399 [(7310,[tP 1 m0]),(7061,[tP 1 (m4 0 4 1 5 2 3 3 2),tP 1 (m4 0 4 1 4 2 4 3 2),tN 0 (m4 0 4 1 4 2 1 3 5),tN 0 (m4 0 4 1 3 2 3 3 2),tN 0 (m4 0 4 1 2 2 4 3 2),tP 1 (m4 0 4 1 2 2 1 3 5),tN 0 (m4 0 3 1 6 2 3 3 2),tP 1 (m4 0 3 1 6 2 2 3 3),tN 0 (m4 0 3 1 5 2 4 3 2),tP 2 (m4 0 3 1 5 2 1 3 5),tN 0 (m3 0 3 1 5 3 6),tP 1 (m4 0 3 1 4 2 3 3 2),tN 0 (m4 0 3 1 4 2 2 3 3),tP 1 (m4 0 3 1 3 2 4 3 4),tP 1 (m4 0 3 1 3 2 4 3 2),tN 1 (m4 0 3 1 3 2 1 3 5),tP 1 (m4 0 3 1 3 2 1 3 3),tP 1 (m3 0 3 1 3 3 6),tN 0 (m4 0 3 1 1 2 4 3 4),tN 0 (m4 0 3 1 1 2 1 3 3),tN 1 (m4 0 2 1 7 2 2 3 3),tN 0 (m4 0 2 1 6 2 1 3 5),tP 3 (m3 0 2 1 6 3 6),tN 0 (m4 0 2 1 4 2 4 3 4),tN 0 (m4 0 2 1 4 2 3 3 1),tP 2 (m4 0 2 1 4 2 2 3 4),tP 1 (m4 0 2 1 4 2 1 3 5),tN 2 (m4 0 2 1 4 2 1 3 3),tN 2 (m3 0 2 1 4 3 6),tP 2 (m4 0 2 1 3 2 2 3 3),tP 1 (m4 0 2 1 2 2 4 3 4),tP 1 (m4 0 2 1 2 2 3 3 1),tN 1 (m4 0 2 1 2 2 2 3 4),tP 3 (m4 0 2 1 2 2 1 3 3),tP 1 (m4 0 1 1 8 2 2 3 3),tN 2 (m3 0 1 1 7 3 6),tP 3 (m4 0 1 1 6 2 2 3 3),tP 1 (m4 0 1 1 5 2 3 3 1),tN 3 (m4 0 1 1 5 2 2 3 4),tP 3 (m4 0 1 1 5 2 1 3 3),tP 3 (m3 0 1 1 5 3 6),tN 5 (m4 0 1 1 4 2 2 3 3),tN 0 (m4 0 1 1 4 2 1 3 4),tN 0 (m4 0 1 1 3 2 3 3 1),tP 4 (m4 0 1 1 3 2 2 3 4),tN 2 (m4 0 1 1 3 2 1 3 3),tP 2 (m4 0 1 1 2 2 2 3 3),tP 1 (m4 0 1 1 2 2 1 3 4),tP 1 (m2 1 8 3 6),tN 1 (m3 1 7 2 2 3 3),tP 2 (m3 1 6 2 2 3 4),tN 0 (m3 1 6 2 1 3 3),tN 0 (m2 1 6 3 6),tP 4 (m3 1 5 2 2 3 3),tP 1 (m3 1 5 2 1 3 4),tN 1 (m3 1 4 2 2 3 4),tP 1 (m3 1 4 2 1 3 3),tN 1 (m3 1 3 2 2 3 3),tN 0 (m3 1 3 2 1 3 4)])],
  .comb 7400 [(7398,[tP 1 m0]),(7382,[tN 0 (m3 0 1 1 3 2 2),tN 0 (m3 0 1 1 2 2 3),tP 1 (m3 0 1 1 1 2 2),tP 1 (m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 7401 [(7399,[tP 1 m0]),(7382,[tN 0 (m4 0 1 1 4 2 2 3 2),tP 1 (m4 0 1 1 3 2 3 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 2),tP 1 (m3 1 5 2 2 3 2),tN 0 (m3 1 4 2 3 3 2),tN 0 (m3 1 3 2 2 3 2),tP 1 (m3 1 2 2 3 3 2)])],
  .comb 7402 [(7268,[tP 1 m0]),(7382,[tP 1 (m2 1 3 2 1),tP 1 (m2 1 2 2 2),tN 0 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 7403 [(7394,[tP 1 m0]),(7382,[tN 0 (m2 1 1 2 2)])],
  .comb 7404 [(7389,[tP 1 m0]),(7382,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

def stepChunk17 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86

theorem step17_ok : checkStepChunk bank (deg3Guards 1) stepChunk17 = true := by
  unfold stepChunk17 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
