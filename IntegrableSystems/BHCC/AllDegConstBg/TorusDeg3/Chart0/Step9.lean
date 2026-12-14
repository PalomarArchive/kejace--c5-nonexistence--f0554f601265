module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step9_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step9_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step9_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step9_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step9_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step9_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step9_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step9_sub0 : List BankStep := [
  .comb 4204 [(3361,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0])],
  .divGuard 4205 4204 0,
  .comb 4206 [(3362,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0])],
  .divGuard 4207 4206 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub0 = true := by decide +kernel

def _p_Chart0_Step9_sub1 : List BankStep := [
  .comb 4208 [(3939,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4209 [(3940,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4210 [(3941,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4211 [(4170,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub1 = true := by decide +kernel

def _p_Chart0_Step9_sub2 : List BankStep := [
  .comb 4212 [(4171,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4213 [(3945,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4214 [(3946,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4215 [(3947,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub2 = true := by decide +kernel

def _p_Chart0_Step9_sub3 : List BankStep := [
  .comb 4216 [(4177,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 0 2 3 1)])],
  .comb 4217 [(3808,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4218 [(3951,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4219 [(3125,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub3 = true := by decide +kernel

def _p_Chart0_Step9_sub4 : List BankStep := [
  .comb 4220 [(3514,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4221 [(3953,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 1)])],
  .divGuard 4222 4221 0,
  .comb 4223 [(3954,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub4 = true := by decide +kernel

def _p_Chart0_Step9_sub5 : List BankStep := [
  .divGuard 4224 4223 0,
  .comb 4225 [(3955,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4226 [(3956,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3948,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4227 [(4191,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub5 = true := by decide +kernel

def _p_Chart0_Step9_sub6 : List BankStep := [
  .comb 4228 [(3418,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4229 [(3457,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4230 [(4186,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])],
  .comb 4231 [(4187,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub6 = true := by decide +kernel

def _p_Chart0_Step9_sub7 : List BankStep := [
  .comb 4232 [(4188,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4233 [(3924,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4234 [(4053,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4235 [(4109,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub7 = true := by decide +kernel

def _p_Chart0_Step9_sub8 : List BankStep := [
  .comb 4236 [(3717,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4237 [(4196,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4238 [(4197,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 2),_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])],
  .comb 4239 [(3798,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub8 = true := by decide +kernel

def _p_Chart0_Step9_sub9 : List BankStep := [
  .comb 4240 [(4054,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4241 [(3801,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4242 [(3616,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4243 [(3721,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub9 = true := by decide +kernel

def _p_Chart0_Step9_sub10 : List BankStep := [
  .comb 4244 [(3803,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 2 2 1 3 1)])],
  .comb 4245 [(3931,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 2 3 1)])],
  .comb 4246 [(4198,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 2 3 1)])],
  .comb 4247 [(4202,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub10 = true := by decide +kernel

def _p_Chart0_Step9_sub11 : List BankStep := [
  .comb 4248 [(4200,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 2)])],
  .comb 4249 [(3608,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4250 [(4203,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])],
  .comb 4251 [(4208,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub11 = true := by decide +kernel

def _p_Chart0_Step9_sub12 : List BankStep := [
  .comb 4252 [(4210,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4253 [(3720,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4254 [(4074,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4255 [(4075,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub12 = true := by decide +kernel

def _p_Chart0_Step9_sub13 : List BankStep := [
  .comb 4256 [(4024,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4257 [(4213,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4258 [(4214,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4259 [(4215,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub13 = true := by decide +kernel

def _p_Chart0_Step9_sub14 : List BankStep := [
  .comb 4260 [(4079,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 2 3 1)])],
  .comb 4261 [(3949,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4262 [(4217,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4263 [(4189,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub14 = true := by decide +kernel

def _p_Chart0_Step9_sub15 : List BankStep := [
  .comb 4264 [(4080,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 2 3 1)])],
  .comb 4265 [(4224,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0])],
  .divGuard 4266 4265 2,
  .divGuard 4267 4266 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub15 = true := by decide +kernel

def _p_Chart0_Step9_sub16 : List BankStep := [
  .comb 4268 [(4225,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4269 [(4226,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4222,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4270 [(4064,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4271 [(4065,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub16 = true := by decide +kernel

def _p_Chart0_Step9_sub17 : List BankStep := [
  .comb 4272 [(4230,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])],
  .comb 4273 [(4263,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 2 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 1 3 2)])],
  .comb 4274 [(3497,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])],
  .comb 4275 [(4190,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub17 = true := by decide +kernel

def _p_Chart0_Step9_sub18 : List BankStep := [
  .comb 4276 [(3511,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4277 [(4117,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4278 [(3061,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4279 [(4257,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub18 = true := by decide +kernel

def _p_Chart0_Step9_sub19 : List BankStep := [
  .comb 4280 [(4248,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4281 [(4201,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4268,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4282 [(3402,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4283 [(3544,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub19 = true := by decide +kernel

def _p_Chart0_Step9_sub20 : List BankStep := [
  .comb 4284 [(3997,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4285 [(3214,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4286 [(3714,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])],
  .comb 4287 [(4150,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub20 = true := by decide +kernel

def _p_Chart0_Step9_sub21 : List BankStep := [
  .comb 4288 [(3965,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 2 3 1)])],
  .comb 4289 [(4155,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 2),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4290 [(4237,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 2 2)])],
  .comb 4291 [(3704,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub21 = true := by decide +kernel

def _p_Chart0_Step9_sub22 : List BankStep := [
  .comb 4292 [(4157,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])],
  .comb 4293 [(3382,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0])],
  .divGuard 4294 4293 0,
  .comb 4295 [(4159,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub22 = true := by decide +kernel

def _p_Chart0_Step9_sub23 : List BankStep := [
  .comb 4296 [(4160,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])],
  .comb 4297 [(4161,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 1 2 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4298 [(4163,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 2 2)])],
  .comb 4299 [(4017,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub23 = true := by decide +kernel

def _p_Chart0_Step9_sub24 : List BankStep := [
  .comb 4300 [(3713,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4301 [(4164,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4302 [(4166,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4303 [(4167,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub24 = true := by decide +kernel

def _p_Chart0_Step9_sub25 : List BankStep := [
  .comb 4304 [(4168,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4305 [(3983,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4306 [(3984,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4307 [(4127,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub25 = true := by decide +kernel

def _p_Chart0_Step9_sub26 : List BankStep := [
  .comb 4308 [(4174,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 2)])],
  .comb 4309 [(4175,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 2)])],
  .comb 4310 [(4176,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4311 [(4216,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub26 = true := by decide +kernel

def _p_Chart0_Step9_sub27 : List BankStep := [
  .comb 4312 [(3332,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 2)])],
  .comb 4313 [(3567,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4314 [(4178,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4315 [(4179,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub27 = true := by decide +kernel

def _p_Chart0_Step9_sub28 : List BankStep := [
  .comb 4316 [(4180,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4027,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4317 [(4046,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4318 [(4048,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4319 [(3469,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub28 = true := by decide +kernel

def _p_Chart0_Step9_sub29 : List BankStep := [
  .comb 4320 [(3839,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4321 [(3529,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4322 [(2807,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4323 [(3827,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub29 = true := by decide +kernel

def _p_Chart0_Step9_sub30 : List BankStep := [
  .comb 4324 [(4043,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4325 [(3345,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 2 1)])],
  .divGuard 4326 4325 1,
  .comb 4327 [(4052,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 2 2),_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub30 = true := by decide +kernel

def _p_Chart0_Step9_sub31 : List BankStep := [
  .comb 4328 [(3764,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])],
  .comb 4329 [(3779,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4330 [(3811,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4331 [(3748,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub31 = true := by decide +kernel

def _p_Chart0_Step9_sub32 : List BankStep := [
  .comb 4332 [(4240,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])],
  .comb 4333 [(4094,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4334 [(4055,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4335 [(4056,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub32 = true := by decide +kernel

def _p_Chart0_Step9_sub33 : List BankStep := [
  .comb 4336 [(4062,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 2 2 1 3 1)])],
  .comb 4337 [(3634,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 2)])],
  .comb 4338 [(3601,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 2 1 3 1)])],
  .comb 4339 [(3756,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub33 = true := by decide +kernel

def _p_Chart0_Step9_sub34 : List BankStep := [
  .comb 4340 [(3853,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])],
  .comb 4341 [(4270,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 2)])],
  .comb 4342 [(3593,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 2 1 3 1)])],
  .comb 4343 [(4067,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub34 = true := by decide +kernel

def _p_Chart0_Step9_sub35 : List BankStep := [
  .comb 4344 [(4069,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4345 [(4071,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0])],
  .divGuard 4346 4345 1,
  .comb 4347 [(3861,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub35 = true := by decide +kernel

def _p_Chart0_Step9_sub36 : List BankStep := [
  .comb 4348 [(4072,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4349 [(4253,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4350 [(4022,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4351 [(4306,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub36 = true := by decide +kernel

def _p_Chart0_Step9_sub37 : List BankStep := [
  .comb 4352 [(4128,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4353 [(4076,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 2)])],
  .comb 4354 [(4077,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 2)])],
  .comb 4355 [(4078,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub37 = true := by decide +kernel

def _p_Chart0_Step9_sub38 : List BankStep := [
  .comb 4356 [(4031,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 2)])],
  .comb 4357 [(4260,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 2 2)])],
  .comb 4358 [(4081,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])],
  .divGuard 4359 4358 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub38 = true := by decide +kernel

def _p_Chart0_Step9_sub39 : List BankStep := [
  .comb 4360 [(4082,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 1)])],
  .divGuard 4361 4360 2,
  .comb 4362 [(4083,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4363 [(4084,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub39 = true := by decide +kernel

def _p_Chart0_Step9_sub40 : List BankStep := [
  .comb 4364 [(4085,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4365 [(4088,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0])],
  .comb 4366 [(4089,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])],
  .divGuard 4367 4366 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub40 = true := by decide +kernel

def _p_Chart0_Step9_sub41 : List BankStep := [
  .comb 4368 [(4090,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(3860,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])],
  .divGuard 4369 4368 3,
  .comb 4370 [(3437,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4371 [(4103,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub41 = true := by decide +kernel

def _p_Chart0_Step9_sub42 : List BankStep := [
  .comb 4372 [(3501,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4373 [(3959,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4374 [(3008,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4375 [(3816,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub42 = true := by decide +kernel

def _p_Chart0_Step9_sub43 : List BankStep := [
  .comb 4376 [(4100,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4377 [(4107,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 2),_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])],
  .comb 4378 [(4288,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4379 [(4108,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub43 = true := by decide +kernel

def _p_Chart0_Step9_sub44 : List BankStep := [
  .comb 4380 [(3881,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4381 [(3767,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4382 [(4038,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4383 [(3676,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub44 = true := by decide +kernel

def _p_Chart0_Step9_sub45 : List BankStep := [
  .comb 4384 [(3770,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 2 3 1)])],
  .comb 4385 [(3968,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4386 [(4112,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 2 1)])],
  .comb 4387 [(4114,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub45 = true := by decide +kernel

def _p_Chart0_Step9_sub46 : List BankStep := [
  .comb 4388 [(4115,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 2 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 2 3 1)])],
  .comb 4389 [(4116,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 2 1 3 1)])],
  .comb 4390 [(3974,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])],
  .comb 4391 [(4118,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub46 = true := by decide +kernel

def _p_Chart0_Step9_sub47 : List BankStep := [
  .comb 4392 [(4120,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])],
  .comb 4393 [(4121,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4394 [(4123,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4395 [(4125,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub47 = true := by decide +kernel

def _p_Chart0_Step9_sub48 : List BankStep := [
  .divGuard 4396 4395 2,
  .comb 4397 [(4349,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4398 [(4350,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4399 [(3981,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub48 = true := by decide +kernel

def _p_Chart0_Step9_sub49 : List BankStep := [
  .comb 4400 [(4255,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4401 [(4126,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4402 [(4025,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4403 [(4129,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub49 = true := by decide +kernel

def _p_Chart0_Step9_sub50 : List BankStep := [
  .comb 4404 [(4130,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 2)])],
  .comb 4405 [(4131,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4406 [(4356,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 2)])],
  .comb 4407 [(4357,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub50 = true := by decide +kernel

def _p_Chart0_Step9_sub51 : List BankStep := [
  .comb 4408 [(3329,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 2 1 3 2)])],
  .comb 4409 [(4132,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 1)])],
  .divGuard 4410 4409 2,
  .comb 4411 [(4133,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub51 = true := by decide +kernel

def _p_Chart0_Step9_sub52 : List BankStep := [
  .comb 4412 [(4134,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4413 [(4137,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .divGuard 4414 4413 3,
  .comb 4415 [(4138,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 2 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub52 = true := by decide +kernel

def _p_Chart0_Step9_sub53 : List BankStep := [
  .divGuard 4416 4415 3,
  .comb 4417 [(4139,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(3338,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4418 [(4093,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4419 [(2994,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub53 = true := by decide +kernel

def _p_Chart0_Step9_sub54 : List BankStep := [
  .comb 4420 [(2995,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4421 [(4102,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4422 [(4371,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4423 [(3004,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub54 = true := by decide +kernel

def _p_Chart0_Step9_sub55 : List BankStep := [
  .comb 4424 [(4104,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4425 [(4105,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 2)])],
  .comb 4426 [(4097,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 1 2 1)])],
  .comb 4427 [(4374,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub55 = true := by decide +kernel

def _p_Chart0_Step9_sub56 : List BankStep := [
  .comb 4428 [(4106,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 2 1 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 2 2 1)])],
  .comb 4429 [(3414,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4430 [(4375,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4431 [(3430,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub56 = true := by decide +kernel

def _p_Chart0_Step9_sub57 : List BankStep := [
  .comb 4432 [(4376,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 1)])],
  .comb 4433 [(3625,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4434 [(3344,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4435 [(4101,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub57 = true := by decide +kernel

def _p_Chart0_Step9_sub58 : List BankStep := [
  .comb 4436 [(4377,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 1 3 1)])],
  .comb 4437 [(4379,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 2 1 2)])],
  .comb 4438 [(4111,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])],
  .divGuard 4439 4438 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub58 = true := by decide +kernel

def _p_Chart0_Step9_sub59 : List BankStep := [
  .comb 4440 [(4235,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])],
  .comb 4441 [(4236,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 2 2 1)])],
  .comb 4442 [(4092,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4443 [(4333,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub59 = true := by decide +kernel

def _p_Chart0_Step9_sub60 : List BankStep := [
  .comb 4444 [(4096,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4445 [(4386,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4446 [(4113,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4447 [(4387,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub60 = true := by decide +kernel

def _p_Chart0_Step9_sub61 : List BankStep := [
  .comb 4448 [(4388,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4449 [(4389,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4450 [(4277,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 2 2 1)])],
  .comb 4451 [(4278,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub61 = true := by decide +kernel

def _p_Chart0_Step9_sub62 : List BankStep := [
  .comb 4452 [(4391,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 2 2 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 1 2 2)])],
  .comb 4453 [(4119,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 3 1 1 2 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 2 2 1)])],
  .comb 4454 [(3072,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 1 2 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])],
  .comb 4455 [(3076,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub62 = true := by decide +kernel

def _p_Chart0_Step9_sub63 : List BankStep := [
  .comb 4456 [(4392,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 2)])],
  .comb 4457 [(4393,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4458 [(4122,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 1)])],
  .comb 4459 [(4394,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub63 = true := by decide +kernel

def _p_Chart0_Step9_sub64 : List BankStep := [
  .comb 4460 [(4401,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 2 1 1)])],
  .comb 4461 [(4307,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 2 2 1)])],
  .comb 4462 [(4352,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 2 2 1)])],
  .comb 4463 [(3340,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub64 = true := by decide +kernel

def _p_Chart0_Step9_sub65 : List BankStep := [
  .comb 4464 [(3341,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4465 [(4098,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4466 [(4403,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 2)])],
  .comb 4467 [(4404,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 3 1 1 2 1 3 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub65 = true := by decide +kernel

def _p_Chart0_Step9_sub66 : List BankStep := [
  .comb 4468 [(4405,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 2 2 2 3 1)])],
  .comb 4469 [(4408,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 2 3 2)])],
  .comb 4470 [(4410,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 1)])],
  .comb 4471 [(4095,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub66 = true := by decide +kernel

def _p_Chart0_Step9_sub67 : List BankStep := [
  .comb 4472 [(4411,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4473 [(4412,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])],
  .comb 4474 [(4135,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4475 [(4136,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub67 = true := by decide +kernel

def _p_Chart0_Step9_sub68 : List BankStep := [
  .comb 4476 [(2986,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4477 [(4414,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 1)])],
  .comb 4478 [(4416,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 1 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4479 [(4417,[_p_Chart0_Step9_tP 1 _p_Chart0_Step9_m0]),(4396,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 2 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub68 = true := by decide +kernel

def _p_Chart0_Step9_sub69 : List BankStep := [
  .comb 4480 [(2935,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 1)])],
  .divGuard 4481 4480 1,
  .comb 4482 [(4442,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 2 1)])],
  .comb 4483 [(4291,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub69 = true := by decide +kernel

def _p_Chart0_Step9_sub70 : List BankStep := [
  .comb 4484 [(3198,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 2 1)])],
  .comb 4485 [(4426,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])],
  .comb 4486 [(4465,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4487 [(4428,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub70 = true := by decide +kernel

def _p_Chart0_Step9_sub71 : List BankStep := [
  .comb 4488 [(3190,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4489 [(3265,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])],
  .comb 4490 [(3607,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 2 1)])],
  .comb 4491 [(3962,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub71 = true := by decide +kernel

def _p_Chart0_Step9_sub72 : List BankStep := [
  .comb 4492 [(4435,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4493 [(2681,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4439,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 2 2)])],
  .comb 4494 [(3883,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 1)])],
  .comb 4495 [(4399,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub72 = true := by decide +kernel

def _p_Chart0_Step9_sub73 : List BankStep := [
  .comb 4496 [(2565,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])],
  .comb 4497 [(2610,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 2 1)])],
  .comb 4498 [(4321,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4499 [(4372,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 2),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub73 = true := by decide +kernel

def _p_Chart0_Step9_sub74 : List BankStep := [
  .comb 4500 [(4400,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4501 [(4485,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4502 [(3886,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4503 [(4427,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub74 = true := by decide +kernel

def _p_Chart0_Step9_sub75 : List BankStep := [
  .comb 4504 [(4487,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 2 2 3 1)])],
  .comb 4505 [(4283,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])],
  .comb 4506 [(4430,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 1 3 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 3)])],
  .comb 4507 [(4432,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 2 1 3 2),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub75 = true := by decide +kernel

def _p_Chart0_Step9_sub76 : List BankStep := [
  .comb 4508 [(3888,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 2)])],
  .comb 4509 [(4491,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 2 3 1)])],
  .comb 4510 [(4434,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4511 [(3819,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub76 = true := by decide +kernel

def _p_Chart0_Step9_sub77 : List BankStep := [
  .comb 4512 [(4328,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 2 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4513 [(4003,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])],
  .comb 4514 [(4378,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 1 3),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])],
  .comb 4515 [(4482,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub77 = true := by decide +kernel

def _p_Chart0_Step9_sub78 : List BankStep := [
  .comb 4516 [(4441,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4517 [(4483,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 3 3 1)])],
  .comb 4518 [(3927,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4519 [(3967,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub78 = true := by decide +kernel

def _p_Chart0_Step9_sub79 : List BankStep := [
  .comb 4520 [(4381,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])],
  .comb 4521 [(4443,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 2 2 1 3 2)])],
  .comb 4522 [(4382,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4523 [(4383,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 2 2 1 3 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub79 = true := by decide +kernel

def _p_Chart0_Step9_sub80 : List BankStep := [
  .comb 4524 [(4384,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 2 2 2 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 2 3 2)])],
  .comb 4525 [(4385,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 1 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 3 2)])],
  .comb 4526 [(4447,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 3)])],
  .comb 4527 [(4448,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub80 = true := by decide +kernel

def _p_Chart0_Step9_sub81 : List BankStep := [
  .comb 4528 [(4449,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 2 1 3 2)])],
  .comb 4529 [(3973,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m3 0 1 1 2 3 2)])],
  .comb 4530 [(4436,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 2 (_p_Chart0_Step9_m3 0 1 2 1 3 2)])],
  .comb 4531 [(4489,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub81 = true := by decide +kernel

def _p_Chart0_Step9_sub82 : List BankStep := [
  .comb 4532 [(4437,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4533 [(4440,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4534 [(4380,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 2)])],
  .comb 4535 [(4390,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 3 3 1),_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub82 = true := by decide +kernel

def _p_Chart0_Step9_sub83 : List BankStep := [
  .comb 4536 [(3975,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 1 3 2)])],
  .comb 4537 [(4453,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4538 [(4454,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4539 [(4452,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub83 = true := by decide +kernel

def _p_Chart0_Step9_sub84 : List BankStep := [
  .comb 4540 [(4493,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 2)])],
  .comb 4541 [(4456,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 3)])],
  .comb 4542 [(4457,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 2)])],
  .comb 4543 [(4458,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub84 = true := by decide +kernel

def _p_Chart0_Step9_sub85 : List BankStep := [
  .comb 4544 [(4459,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 2)])],
  .comb 4545 [(4397,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 2 3 1)])],
  .comb 4546 [(4305,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4547 [(4402,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub85 = true := by decide +kernel

def _p_Chart0_Step9_sub86 : List BankStep := [
  .comb 4548 [(4211,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4549 [(4460,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])],
  .comb 4550 [(4486,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 2 1 3 2)])],
  .comb 4551 [(4466,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub86 = true := by decide +kernel

def _p_Chart0_Step9_sub87 : List BankStep := [
  .comb 4552 [(4467,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 3)])],
  .comb 4553 [(4468,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m4 0 2 1 1 2 2 3 2)])],
  .comb 4554 [(4406,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 1 1 3 3)])],
  .comb 4555 [(4311,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub87 = true := by decide +kernel

def _p_Chart0_Step9_sub88 : List BankStep := [
  .comb 4556 [(4407,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 2 3 1)])],
  .comb 4557 [(4469,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 2 3 2),_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m2 2 1 3 3)])],
  .comb 4558 [(4471,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 2 3 2),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 3)])],
  .comb 4559 [(4472,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub88 = true := by decide +kernel

def _p_Chart0_Step9_sub89 : List BankStep := [
  .comb 4560 [(4473,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 2 1 3 1)])],
  .comb 4561 [(4444,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 2 2 1 3 3),_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m3 1 1 2 1 3 4)])],
  .comb 4562 [(4446,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4563 [(4445,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub89 = true := by decide +kernel

def _p_Chart0_Step9_sub90 : List BankStep := [
  .comb 4564 [(4488,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 2 2 1 3 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 2 3 1)])],
  .comb 4565 [(4479,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4463,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m3 0 1 1 1 3 2)])],
  .comb 4566 [(4418,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 2 3 1)])],
  .comb 4567 [(4037,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub90 = true := by decide +kernel

def _p_Chart0_Step9_sub91 : List BankStep := [
  .divGuard 4568 4567 2,
  .comb 4569 [(4182,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4570 [(3906,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4571 [(3919,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub91 = true := by decide +kernel

def _p_Chart0_Step9_sub92 : List BankStep := [
  .comb 4572 [(4184,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 2 1 3 1)])],
  .comb 4573 [(4185,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 3 1)])],
  .comb 4574 [(3908,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 1 3 1)])],
  .comb 4575 [(4192,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub92 = true := by decide +kernel

def _p_Chart0_Step9_sub93 : List BankStep := [
  .comb 4576 [(3920,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 1 2 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 2 2 1)])],
  .comb 4577 [(3921,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4578 [(4231,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 2),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 2 1)])],
  .comb 4579 [(4232,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub93 = true := by decide +kernel

def _p_Chart0_Step9_sub94 : List BankStep := [
  .comb 4580 [(4193,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m1 0 2)])],
  .comb 4581 [(4194,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 1 3 1)])],
  .comb 4582 [(4272,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 1 1 2 1)])],
  .comb 4583 [(4233,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub94 = true := by decide +kernel

def _p_Chart0_Step9_sub95 : List BankStep := [
  .comb 4584 [(4275,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 2 2)])],
  .comb 4585 [(3917,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 3 2 2)])],
  .comb 4586 [(4532,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4587 [(4156,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub95 = true := by decide +kernel

def _p_Chart0_Step9_sub96 : List BankStep := [
  .comb 4588 [(4290,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 1 3 1)])],
  .comb 4589 [(4518,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 1 1 1 3 1)])],
  .comb 4590 [(4238,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m2 0 2 1 2),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 2 1 1 2 1),_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 0 1 1 2 2 1)])],
  .comb 4591 [(4521,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub96 = true := by decide +kernel

def _p_Chart0_Step9_sub97 : List BankStep := [
  .comb 4592 [(4522,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 1 (_p_Chart0_Step9_m3 1 1 2 1 3 1)])],
  .comb 4593 [(3929,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m1 0 2)])],
  .divGuard 4594 4593 1,
  .divGuard 4595 4594 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub97 = true := by decide +kernel

def _p_Chart0_Step9_sub98 : List BankStep := [
  .comb 4596 [(4561,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 2 2 2 3 2)])],
  .comb 4597 [(3930,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 1 1 1 2 1 3 2)])],
  .comb 4598 [(4042,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 1 1 2 1 3 2)])],
  .comb 4599 [(4245,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tP 2 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub98 = true := by decide +kernel

def _p_Chart0_Step9_sub99 : List BankStep := [
  .comb 4600 [(3932,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4601 [(4246,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m3 0 2 1 2 3 1)])],
  .comb 4602 [(4199,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 1 (_p_Chart0_Step9_m3 0 3 1 1 3 1),_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 2 3 1)])],
  .comb 4603 [(4281,[_p_Chart0_Step9_tN 0 _p_Chart0_Step9_m0]),(4207,[_p_Chart0_Step9_tN 0 (_p_Chart0_Step9_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step9_sub99 = true := by decide +kernel

def stepChunk9 : List BankStep := _p_Chart0_Step9_sub0 ++ _p_Chart0_Step9_sub1 ++ _p_Chart0_Step9_sub2 ++ _p_Chart0_Step9_sub3 ++ _p_Chart0_Step9_sub4 ++ _p_Chart0_Step9_sub5 ++ _p_Chart0_Step9_sub6 ++ _p_Chart0_Step9_sub7 ++ _p_Chart0_Step9_sub8 ++ _p_Chart0_Step9_sub9 ++ _p_Chart0_Step9_sub10 ++ _p_Chart0_Step9_sub11 ++ _p_Chart0_Step9_sub12 ++ _p_Chart0_Step9_sub13 ++ _p_Chart0_Step9_sub14 ++ _p_Chart0_Step9_sub15 ++ _p_Chart0_Step9_sub16 ++ _p_Chart0_Step9_sub17 ++ _p_Chart0_Step9_sub18 ++ _p_Chart0_Step9_sub19 ++ _p_Chart0_Step9_sub20 ++ _p_Chart0_Step9_sub21 ++ _p_Chart0_Step9_sub22 ++ _p_Chart0_Step9_sub23 ++ _p_Chart0_Step9_sub24 ++ _p_Chart0_Step9_sub25 ++ _p_Chart0_Step9_sub26 ++ _p_Chart0_Step9_sub27 ++ _p_Chart0_Step9_sub28 ++ _p_Chart0_Step9_sub29 ++ _p_Chart0_Step9_sub30 ++ _p_Chart0_Step9_sub31 ++ _p_Chart0_Step9_sub32 ++ _p_Chart0_Step9_sub33 ++ _p_Chart0_Step9_sub34 ++ _p_Chart0_Step9_sub35 ++ _p_Chart0_Step9_sub36 ++ _p_Chart0_Step9_sub37 ++ _p_Chart0_Step9_sub38 ++ _p_Chart0_Step9_sub39 ++ _p_Chart0_Step9_sub40 ++ _p_Chart0_Step9_sub41 ++ _p_Chart0_Step9_sub42 ++ _p_Chart0_Step9_sub43 ++ _p_Chart0_Step9_sub44 ++ _p_Chart0_Step9_sub45 ++ _p_Chart0_Step9_sub46 ++ _p_Chart0_Step9_sub47 ++ _p_Chart0_Step9_sub48 ++ _p_Chart0_Step9_sub49 ++ _p_Chart0_Step9_sub50 ++ _p_Chart0_Step9_sub51 ++ _p_Chart0_Step9_sub52 ++ _p_Chart0_Step9_sub53 ++ _p_Chart0_Step9_sub54 ++ _p_Chart0_Step9_sub55 ++ _p_Chart0_Step9_sub56 ++ _p_Chart0_Step9_sub57 ++ _p_Chart0_Step9_sub58 ++ _p_Chart0_Step9_sub59 ++ _p_Chart0_Step9_sub60 ++ _p_Chart0_Step9_sub61 ++ _p_Chart0_Step9_sub62 ++ _p_Chart0_Step9_sub63 ++ _p_Chart0_Step9_sub64 ++ _p_Chart0_Step9_sub65 ++ _p_Chart0_Step9_sub66 ++ _p_Chart0_Step9_sub67 ++ _p_Chart0_Step9_sub68 ++ _p_Chart0_Step9_sub69 ++ _p_Chart0_Step9_sub70 ++ _p_Chart0_Step9_sub71 ++ _p_Chart0_Step9_sub72 ++ _p_Chart0_Step9_sub73 ++ _p_Chart0_Step9_sub74 ++ _p_Chart0_Step9_sub75 ++ _p_Chart0_Step9_sub76 ++ _p_Chart0_Step9_sub77 ++ _p_Chart0_Step9_sub78 ++ _p_Chart0_Step9_sub79 ++ _p_Chart0_Step9_sub80 ++ _p_Chart0_Step9_sub81 ++ _p_Chart0_Step9_sub82 ++ _p_Chart0_Step9_sub83 ++ _p_Chart0_Step9_sub84 ++ _p_Chart0_Step9_sub85 ++ _p_Chart0_Step9_sub86 ++ _p_Chart0_Step9_sub87 ++ _p_Chart0_Step9_sub88 ++ _p_Chart0_Step9_sub89 ++ _p_Chart0_Step9_sub90 ++ _p_Chart0_Step9_sub91 ++ _p_Chart0_Step9_sub92 ++ _p_Chart0_Step9_sub93 ++ _p_Chart0_Step9_sub94 ++ _p_Chart0_Step9_sub95 ++ _p_Chart0_Step9_sub96 ++ _p_Chart0_Step9_sub97 ++ _p_Chart0_Step9_sub98 ++ _p_Chart0_Step9_sub99

theorem step9_ok : checkStepChunk bank (deg3Guards 0) stepChunk9 = true := by
  unfold stepChunk9 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
