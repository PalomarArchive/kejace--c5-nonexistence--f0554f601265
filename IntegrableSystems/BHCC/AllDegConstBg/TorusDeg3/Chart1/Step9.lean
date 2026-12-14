module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step9_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step9_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step9_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step9_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step9_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step9_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step9_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step9_sub0 : List BankStep := [
  .divGuard 4243 4242 2,
  .comb 4244 [(3557,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4245 [(4204,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])],
  .comb 4246 [(4207,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub0 = true := by decide +kernel

def _p_Chart1_Step9_sub1 : List BankStep := [
  .comb 4247 [(3547,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])],
  .comb 4248 [(4212,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4249 [(3555,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4250 [(4200,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub1 = true := by decide +kernel

def _p_Chart1_Step9_sub2 : List BankStep := [
  .comb 4251 [(3174,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4252 [(3132,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4196,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 1)])],
  .divGuard 4253 4252 2,
  .comb 4254 [(3178,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub2 = true := by decide +kernel

def _p_Chart1_Step9_sub3 : List BankStep := [
  .comb 4255 [(3702,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4256 [(4227,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4257 [(3763,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4258 [(4230,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub3 = true := by decide +kernel

def _p_Chart1_Step9_sub4 : List BankStep := [
  .comb 4259 [(3362,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4260 [(3154,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4261 [(4024,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 2)])],
  .comb 4262 [(4044,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub4 = true := by decide +kernel

def _p_Chart1_Step9_sub5 : List BankStep := [
  .comb 4263 [(4061,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 2 3 1)])],
  .comb 4264 [(4012,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4265 [(4077,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 2 2 1)])],
  .comb 4266 [(3673,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub5 = true := by decide +kernel

def _p_Chart1_Step9_sub6 : List BankStep := [
  .divGuard 4267 4266 1,
  .divGuard 4268 4267 2,
  .comb 4269 [(3906,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 2)])],
  .comb 4270 [(4002,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub6 = true := by decide +kernel

def _p_Chart1_Step9_sub7 : List BankStep := [
  .comb 4271 [(4016,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4272 [(4017,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 3 1)])],
  .comb 4273 [(4003,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])],
  .comb 4274 [(4085,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub7 = true := by decide +kernel

def _p_Chart1_Step9_sub8 : List BankStep := [
  .comb 4275 [(4018,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 2 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])],
  .comb 4276 [(4005,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1)])],
  .comb 4277 [(3999,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4278 [(4080,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub8 = true := by decide +kernel

def _p_Chart1_Step9_sub9 : List BankStep := [
  .comb 4279 [(4014,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4280 [(4015,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4281 [(3986,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4282 [(4037,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub9 = true := by decide +kernel

def _p_Chart1_Step9_sub10 : List BankStep := [
  .comb 4283 [(3538,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4284 [(3539,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4285 [(3303,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 1)])],
  .comb 4286 [(3330,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub10 = true := by decide +kernel

def _p_Chart1_Step9_sub11 : List BankStep := [
  .comb 4287 [(4007,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4288 [(4019,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4289 [(4021,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 2)])],
  .comb 4290 [(4248,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub11 = true := by decide +kernel

def _p_Chart1_Step9_sub12 : List BankStep := [
  .comb 4291 [(3406,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4292 [(3407,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4233,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])],
  .comb 4293 [(3676,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 0 1)])],
  .divGuard 4294 4293 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub12 = true := by decide +kernel

def _p_Chart1_Step9_sub13 : List BankStep := [
  .comb 4295 [(3984,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4296 [(3663,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4297 [(4221,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])],
  .comb 4298 [(4222,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub13 = true := by decide +kernel

def _p_Chart1_Step9_sub14 : List BankStep := [
  .divGuard 4299 4298 0,
  .comb 4300 [(3683,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4301 [(3675,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 1 1 2 3 1)])],
  .comb 4302 [(4245,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub14 = true := by decide +kernel

def _p_Chart1_Step9_sub15 : List BankStep := [
  .comb 4303 [(4225,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4304 [(4246,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])],
  .comb 4305 [(3890,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4306 [(4256,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub15 = true := by decide +kernel

def _p_Chart1_Step9_sub16 : List BankStep := [
  .comb 4307 [(4258,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4308 [(4290,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])],
  .comb 4309 [(4234,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4268,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])],
  .comb 4310 [(3970,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub16 = true := by decide +kernel

def _p_Chart1_Step9_sub17 : List BankStep := [
  .comb 4311 [(3410,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4312 [(3173,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4313 [(3192,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4314 [(3848,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub17 = true := by decide +kernel

def _p_Chart1_Step9_sub18 : List BankStep := [
  .comb 4315 [(3343,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1)])],
  .divGuard 4316 4315 0,
  .comb 4317 [(3245,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4318 [(3907,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub18 = true := by decide +kernel

def _p_Chart1_Step9_sub19 : List BankStep := [
  .comb 4319 [(3862,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4320 [(3206,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4321 [(3120,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 1)])],
  .comb 4322 [(4307,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub19 = true := by decide +kernel

def _p_Chart1_Step9_sub20 : List BankStep := [
  .comb 4323 [(3312,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 3 1)])],
  .comb 4324 [(3588,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])],
  .comb 4325 [(3255,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 2)])],
  .comb 4326 [(3583,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4294,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub20 = true := by decide +kernel

def _p_Chart1_Step9_sub21 : List BankStep := [
  .comb 4327 [(4124,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4328 [(3409,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4329 [(2971,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4330 [(3038,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub21 = true := by decide +kernel

def _p_Chart1_Step9_sub22 : List BankStep := [
  .comb 4331 [(4313,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4332 [(4314,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4333 [(4319,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4334 [(4320,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub22 = true := by decide +kernel

def _p_Chart1_Step9_sub23 : List BankStep := [
  .comb 4335 [(4231,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4336 [(3052,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 2)])],
  .comb 4337 [(4323,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 3 1)])],
  .comb 4338 [(4324,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub23 = true := by decide +kernel

def _p_Chart1_Step9_sub24 : List BankStep := [
  .comb 4339 [(4261,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4340 [(4326,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4316,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1)])],
  .comb 4341 [(4254,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4342 [(3740,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub24 = true := by decide +kernel

def _p_Chart1_Step9_sub25 : List BankStep := [
  .comb 4343 [(4334,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4344 [(3764,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4345 [(4259,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4346 [(3363,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub25 = true := by decide +kernel

def _p_Chart1_Step9_sub26 : List BankStep := [
  .comb 4347 [(4076,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4348 [(4265,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4349 [(4084,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 1 1 2 3 1)])],
  .comb 4350 [(4272,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub26 = true := by decide +kernel

def _p_Chart1_Step9_sub27 : List BankStep := [
  .comb 4351 [(4273,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])],
  .comb 4352 [(4274,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 1 1 2 2 1)])],
  .comb 4353 [(4275,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 2 1 1 2 1)])],
  .comb 4354 [(4277,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub27 = true := by decide +kernel

def _p_Chart1_Step9_sub28 : List BankStep := [
  .comb 4355 [(4278,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4356 [(4279,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4357 [(3973,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4358 [(4142,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub28 = true := by decide +kernel

def _p_Chart1_Step9_sub29 : List BankStep := [
  .comb 4359 [(4283,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4360 [(4284,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4361 [(4285,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 1)])],
  .comb 4362 [(3329,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub29 = true := by decide +kernel

def _p_Chart1_Step9_sub30 : List BankStep := [
  .divGuard 4363 4362 1,
  .comb 4364 [(4288,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 2 3 1)])],
  .comb 4365 [(4088,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4366 [(4289,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub30 = true := by decide +kernel

def _p_Chart1_Step9_sub31 : List BankStep := [
  .comb 4367 [(4337,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 2 3 1)])],
  .comb 4368 [(3797,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4369 [(3828,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4370 [(4291,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub31 = true := by decide +kernel

def _p_Chart1_Step9_sub32 : List BankStep := [
  .comb 4371 [(4292,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4286,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])],
  .comb 4372 [(4341,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4373 [(3701,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4374 [(3739,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub32 = true := by decide +kernel

def _p_Chart1_Step9_sub33 : List BankStep := [
  .comb 4375 [(4226,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4376 [(4228,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 2)])],
  .comb 4377 [(4335,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 1)])],
  .comb 4378 [(4346,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub33 = true := by decide +kernel

def _p_Chart1_Step9_sub34 : List BankStep := [
  .comb 4379 [(4260,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4380 [(4123,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4381 [(3996,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])],
  .comb 4382 [(3997,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub34 = true := by decide +kernel

def _p_Chart1_Step9_sub35 : List BankStep := [
  .comb 4383 [(4347,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4384 [(4348,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 2),_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4385 [(4078,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4386 [(4079,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub35 = true := by decide +kernel

def _p_Chart1_Step9_sub36 : List BankStep := [
  .comb 4387 [(4081,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4388 [(3899,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 2)])],
  .comb 4389 [(4001,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])],
  .comb 4390 [(4083,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub36 = true := by decide +kernel

def _p_Chart1_Step9_sub37 : List BankStep := [
  .comb 4391 [(4270,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])],
  .comb 4392 [(4349,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 2 3 1)])],
  .comb 4393 [(4353,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 1 1 2 1)])],
  .comb 4394 [(4351,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub37 = true := by decide +kernel

def _p_Chart1_Step9_sub38 : List BankStep := [
  .comb 4395 [(4276,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4396 [(3891,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 2)])],
  .comb 4397 [(4354,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4398 [(4356,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub38 = true := by decide +kernel

def _p_Chart1_Step9_sub39 : List BankStep := [
  .comb 4399 [(4000,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4400 [(4065,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4401 [(4050,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4402 [(4143,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub39 = true := by decide +kernel

def _p_Chart1_Step9_sub40 : List BankStep := [
  .comb 4403 [(4359,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4404 [(4360,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4405 [(4361,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 1)])],
  .comb 4406 [(4054,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub40 = true := by decide +kernel

def _p_Chart1_Step9_sub41 : List BankStep := [
  .comb 4407 [(4287,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4408 [(4365,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4409 [(4247,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m2 2 2 3 1)])],
  .comb 4410 [(4148,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub41 = true := by decide +kernel

def _p_Chart1_Step9_sub42 : List BankStep := [
  .comb 4411 [(4370,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4412 [(4371,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4363,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4413 [(4243,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0])],
  .divGuard 4414 4413 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub42 = true := by decide +kernel

def _p_Chart1_Step9_sub43 : List BankStep := [
  .comb 4415 [(4244,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4416 [(3411,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4417 [(4220,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4418 [(4064,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub43 = true := by decide +kernel

def _p_Chart1_Step9_sub44 : List BankStep := [
  .comb 4419 [(4223,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4420 [(3403,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4421 [(4224,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4422 [(4375,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub44 = true := by decide +kernel

def _p_Chart1_Step9_sub45 : List BankStep := [
  .comb 4423 [(4376,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4424 [(4377,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1)])],
  .comb 4425 [(4409,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])],
  .comb 4426 [(4239,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub45 = true := by decide +kernel

def _p_Chart1_Step9_sub46 : List BankStep := [
  .comb 4427 [(4232,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4253,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])],
  .comb 4428 [(4372,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 2 2 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4429 [(4412,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4430 [(4416,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub46 = true := by decide +kernel

def _p_Chart1_Step9_sub47 : List BankStep := [
  .comb 4431 [(3415,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4432 [(3347,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4433 [(3420,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4434 [(3776,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub47 = true := by decide +kernel

def _p_Chart1_Step9_sub48 : List BankStep := [
  .comb 4435 [(4255,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 2)])],
  .comb 4436 [(3798,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 3 1)])],
  .comb 4437 [(4342,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4438 [(3772,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub48 = true := by decide +kernel

def _p_Chart1_Step9_sub49 : List BankStep := [
  .comb 4439 [(3876,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 2 3 1)])],
  .comb 4440 [(4343,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 2),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4441 [(4395,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4442 [(4427,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub49 = true := by decide +kernel

def _p_Chart1_Step9_sub50 : List BankStep := [
  .comb 4443 [(4403,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 2)])],
  .comb 4444 [(4339,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 3)])],
  .comb 4445 [(4262,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 2 2 1 3 1)])],
  .comb 4446 [(4263,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub50 = true := by decide +kernel

def _p_Chart1_Step9_sub51 : List BankStep := [
  .comb 4447 [(4327,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4448 [(4383,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 2 1 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 3 1)])],
  .comb 4449 [(4264,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 2 3 1)])],
  .comb 4450 [(4384,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 2 1 1 2 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub51 = true := by decide +kernel

def _p_Chart1_Step9_sub52 : List BankStep := [
  .comb 4451 [(4235,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])],
  .comb 4452 [(4236,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 2)])],
  .comb 4453 [(4418,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1)])],
  .comb 4454 [(4405,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub52 = true := by decide +kernel

def _p_Chart1_Step9_sub53 : List BankStep := [
  .comb 4455 [(4330,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4456 [(4269,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 3)])],
  .comb 4457 [(4238,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 3)])],
  .comb 4458 [(4391,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 2 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub53 = true := by decide +kernel

def _p_Chart1_Step9_sub54 : List BankStep := [
  .comb 4459 [(4271,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 2)])],
  .comb 4460 [(4392,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 2 1 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4461 [(4350,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 3 1 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 3 3 1)])],
  .comb 4462 [(3874,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub54 = true := by decide +kernel

def _p_Chart1_Step9_sub55 : List BankStep := [
  .comb 4463 [(4352,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 2 1 2 2 1)])],
  .comb 4464 [(4393,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m3 0 3 1 1 2 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 3 2 1)])],
  .comb 4465 [(4404,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 2)])],
  .comb 4466 [(4240,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub55 = true := by decide +kernel

def _p_Chart1_Step9_sub56 : List BankStep := [
  .comb 4467 [(4408,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 2 1 1)])],
  .comb 4468 [(4355,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 2)])],
  .comb 4469 [(4398,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 3 2 1 3 1)])],
  .comb 4470 [(4358,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub56 = true := by decide +kernel

def _p_Chart1_Step9_sub57 : List BankStep := [
  .comb 4471 [(4280,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 2 3 1)])],
  .comb 4472 [(4367,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 3 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 3 1)])],
  .comb 4473 [(4282,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 2)])],
  .comb 4474 [(3873,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub57 = true := by decide +kernel

def _p_Chart1_Step9_sub58 : List BankStep := [
  .comb 4475 [(4364,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 3 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 3 1)])],
  .comb 4476 [(4407,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 2 2 1)])],
  .comb 4477 [(4425,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 2)])],
  .comb 4478 [(4308,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub58 = true := by decide +kernel

def _p_Chart1_Step9_sub59 : List BankStep := [
  .comb 4479 [(4366,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 3)])],
  .comb 4480 [(4251,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 2)])],
  .comb 4481 [(4368,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4482 [(4369,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub59 = true := by decide +kernel

def _p_Chart1_Step9_sub60 : List BankStep := [
  .comb 4483 [(4420,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 3 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 1 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 2 1 3 1)])],
  .comb 4484 [(4411,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4304,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 2 2 1)])],
  .comb 4485 [(4428,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4486 [(4429,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1),_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub60 = true := by decide +kernel

def _p_Chart1_Step9_sub61 : List BankStep := [
  .comb 4487 [(4328,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4488 [(3182,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4489 [(3137,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4490 [(3845,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub61 = true := by decide +kernel

def _p_Chart1_Step9_sub62 : List BankStep := [
  .comb 4491 [(3188,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])],
  .comb 4492 [(3849,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])],
  .comb 4493 [(3713,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 2)])],
  .comb 4494 [(3908,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub62 = true := by decide +kernel

def _p_Chart1_Step9_sub63 : List BankStep := [
  .comb 4495 [(4422,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 2)])],
  .comb 4496 [(4424,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 3)])],
  .comb 4497 [(4423,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 2),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 3)])],
  .comb 4498 [(4442,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub63 = true := by decide +kernel

def _p_Chart1_Step9_sub64 : List BankStep := [
  .comb 4499 [(4338,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 3 2 2)])],
  .comb 4500 [(4309,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4501 [(4380,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])],
  .comb 4502 [(4445,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub64 = true := by decide +kernel

def _p_Chart1_Step9_sub65 : List BankStep := [
  .comb 4503 [(4381,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])],
  .comb 4504 [(4382,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 2 3 1)])],
  .comb 4505 [(4446,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4506 [(4447,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 2 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub65 = true := by decide +kernel

def _p_Chart1_Step9_sub66 : List BankStep := [
  .comb 4507 [(4448,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4508 [(4310,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4509 [(4295,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])],
  .comb 4510 [(4449,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub66 = true := by decide +kernel

def _p_Chart1_Step9_sub67 : List BankStep := [
  .comb 4511 [(4450,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 3 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])],
  .comb 4512 [(4385,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4513 [(4386,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 2 3 1)])],
  .comb 4514 [(4453,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub67 = true := by decide +kernel

def _p_Chart1_Step9_sub68 : List BankStep := [
  .comb 4515 [(4454,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 2)])],
  .comb 4516 [(4388,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 1 1 2 2 3 2),_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 1 1 2 1 3 3)])],
  .comb 4517 [(4389,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 3 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 2 3 2)])],
  .comb 4518 [(4390,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 2 2 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub68 = true := by decide +kernel

def _p_Chart1_Step9_sub69 : List BankStep := [
  .comb 4519 [(4455,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 1 2 2 3 3 1),_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 1 1 2 4 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 3 3 2)])],
  .comb 4520 [(3905,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 2)])],
  .comb 4521 [(4456,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 1 2 2 3 2),_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 0 1 2 1 3 3)])],
  .comb 4522 [(4458,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 3 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub69 = true := by decide +kernel

def _p_Chart1_Step9_sub70 : List BankStep := [
  .comb 4523 [(4459,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 2 1 3 2)])],
  .comb 4524 [(4317,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 2)])],
  .comb 4525 [(4460,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4526 [(4461,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub70 = true := by decide +kernel

def _p_Chart1_Step9_sub71 : List BankStep := [
  .comb 4527 [(4301,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4528 [(4394,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 3)])],
  .comb 4529 [(4463,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 2 2)])],
  .comb 4530 [(4441,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub71 = true := by decide +kernel

def _p_Chart1_Step9_sub72 : List BankStep := [
  .divGuard 4531 4530 2,
  .comb 4532 [(4464,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 2 1 1 2 2)])],
  .comb 4533 [(4465,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 2)])],
  .comb 4534 [(4396,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub72 = true := by decide +kernel

def _p_Chart1_Step9_sub73 : List BankStep := [
  .comb 4535 [(4321,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 2 2 1)])],
  .comb 4536 [(4336,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 2 2 2 3 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 3 3 2)])],
  .comb 4537 [(4325,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 2)])],
  .comb 4538 [(4340,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub73 = true := by decide +kernel

def _p_Chart1_Step9_sub74 : List BankStep := [
  .comb 4539 [(4414,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 1)])],
  .comb 4540 [(4467,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4541 [(4479,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4542 [(4475,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub74 = true := by decide +kernel

def _p_Chart1_Step9_sub75 : List BankStep := [
  .comb 4543 [(4468,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4544 [(4469,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1)])],
  .comb 4545 [(4397,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 2)])],
  .comb 4546 [(4399,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub75 = true := by decide +kernel

def _p_Chart1_Step9_sub76 : List BankStep := [
  .comb 4547 [(4400,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 2)])],
  .comb 4548 [(4402,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4549 [(4471,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])],
  .comb 4550 [(4281,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub76 = true := by decide +kernel

def _p_Chart1_Step9_sub77 : List BankStep := [
  .comb 4551 [(3903,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 2)])],
  .comb 4552 [(4387,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4553 [(4443,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 2)])],
  .comb 4554 [(4410,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub77 = true := by decide +kernel

def _p_Chart1_Step9_sub78 : List BankStep := [
  .comb 4555 [(4406,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 3 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 2 3 2)])],
  .comb 4556 [(4476,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 2)])],
  .comb 4557 [(4478,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 2 3 2)])],
  .comb 4558 [(4477,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 1 (_p_Chart1_Step9_m3 1 1 2 2 3 1),_p_Chart1_Step9_tP 2 (_p_Chart1_Step9_m2 2 3 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub78 = true := by decide +kernel

def _p_Chart1_Step9_sub79 : List BankStep := [
  .comb 4559 [(4472,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 2 1 2 2 1 3 1)])],
  .comb 4560 [(4329,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 3 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 2 3 2)])],
  .comb 4561 [(4312,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 2 2 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 2 2 1 3 2)])],
  .comb 4562 [(4484,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4302,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub79 = true := by decide +kernel

def _p_Chart1_Step9_sub80 : List BankStep := [
  .comb 4563 [(4541,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4444,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0])],
  .comb 4564 [(3904,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4565 [(4440,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4566 [(4559,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub80 = true := by decide +kernel

def _p_Chart1_Step9_sub81 : List BankStep := [
  .comb 4567 [(3841,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4568 [(4515,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4569 [(3857,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])],
  .comb 4570 [(4499,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub81 = true := by decide +kernel

def _p_Chart1_Step9_sub82 : List BankStep := [
  .comb 4571 [(4068,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4572 [(3989,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4573 [(3484,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4574 [(4529,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub82 = true := by decide +kernel

def _p_Chart1_Step9_sub83 : List BankStep := [
  .comb 4575 [(4532,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4485,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4576 [(4038,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4577 [(4133,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4578 [(4495,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub83 = true := by decide +kernel

def _p_Chart1_Step9_sub84 : List BankStep := [
  .comb 4579 [(4558,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 2)])],
  .comb 4580 [(3780,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 1 3 1)])],
  .comb 4581 [(4498,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4582 [(3794,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub84 = true := by decide +kernel

def _p_Chart1_Step9_sub85 : List BankStep := [
  .comb 4583 [(3872,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4584 [(3247,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4585 [(4553,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4586 [(4528,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub85 = true := by decide +kernel

def _p_Chart1_Step9_sub86 : List BankStep := [
  .comb 4587 [(4574,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4486,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4588 [(3808,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4589 [(4306,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4590 [(3822,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub86 = true := by decide +kernel

def _p_Chart1_Step9_sub87 : List BankStep := [
  .comb 4591 [(4557,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 2)])],
  .comb 4592 [(3892,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 3 1)])],
  .comb 4593 [(4055,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4594 [(3979,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub87 = true := by decide +kernel

def _p_Chart1_Step9_sub88 : List BankStep := [
  .comb 4595 [(4500,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4596 [(3258,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4597 [(4533,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4598 [(4586,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub88 = true := by decide +kernel

def _p_Chart1_Step9_sub89 : List BankStep := [
  .comb 4599 [(4575,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4562,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 1 1)])],
  .comb 4600 [(4591,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4595,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4601 [(4589,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4595,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 0 1)])],
  .divGuard 4602 4601 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub89 = true := by decide +kernel

def _p_Chart1_Step9_sub90 : List BankStep := [
  .comb 4603 [(4600,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4602,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4604 [(3140,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4605 [(3725,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 2 1)])],
  .comb 4606 [(2731,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub90 = true := by decide +kernel

def _p_Chart1_Step9_sub91 : List BankStep := [
  .comb 4607 [(3861,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4608 [(4095,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4609 [(4098,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4610 [(3977,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub91 = true := by decide +kernel

def _p_Chart1_Step9_sub92 : List BankStep := [
  .comb 4611 [(4042,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 2 3 1)])],
  .comb 4612 [(3981,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 1 2)])],
  .comb 4613 [(4503,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 2)])],
  .comb 4614 [(4508,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub92 = true := by decide +kernel

def _p_Chart1_Step9_sub93 : List BankStep := [
  .comb 4615 [(3962,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 1 1 2 1 3 2)])],
  .comb 4616 [(4051,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4617 [(3974,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 2 2 3 1)])],
  .comb 4618 [(3886,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub93 = true := by decide +kernel

def _p_Chart1_Step9_sub94 : List BankStep := [
  .comb 4619 [(3965,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 2 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 1)])],
  .comb 4620 [(3978,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 2 2 1 3 1)])],
  .comb 4621 [(4594,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 2)])],
  .comb 4622 [(3957,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub94 = true := by decide +kernel

def _p_Chart1_Step9_sub95 : List BankStep := [
  .comb 4623 [(4045,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4624 [(3896,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1)])],
  .comb 4625 [(3971,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 1)])],
  .comb 4626 [(4357,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub95 = true := by decide +kernel

def _p_Chart1_Step9_sub96 : List BankStep := [
  .comb 4627 [(4549,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 0 1 3 1)])],
  .comb 4628 [(3918,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4629 [(3540,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 1 2 2 3 2)])],
  .comb 4630 [(3305,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub96 = true := by decide +kernel

def _p_Chart1_Step9_sub97 : List BankStep := [
  .comb 4631 [(2903,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m4 0 1 1 2 2 2 3 1)])],
  .comb 4632 [(4542,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 0 1 1 1 2 1)])],
  .comb 4633 [(3170,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m3 1 1 2 1 3 1)])],
  .comb 4634 [(3171,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub97 = true := by decide +kernel

def _p_Chart1_Step9_sub98 : List BankStep := [
  .comb 4635 [(2776,[_p_Chart1_Step9_tP 1 _p_Chart1_Step9_m0]),(4094,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 1 2 1)])],
  .comb 4636 [(4058,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m3 0 1 1 1 2 1),_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 1 2 2 1)])],
  .comb 4637 [(3684,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 3 1)])],
  .comb 4638 [(3795,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub98 = true := by decide +kernel

def _p_Chart1_Step9_sub99 : List BankStep := [
  .comb 4639 [(2739,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m1 0 1)])],
  .comb 4640 [(4184,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 2 1 3 1)])],
  .comb 4641 [(3947,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tP 1 (_p_Chart1_Step9_m2 0 1 2 1)])],
  .comb 4642 [(4185,[_p_Chart1_Step9_tN 0 _p_Chart1_Step9_m0]),(4183,[_p_Chart1_Step9_tN 0 (_p_Chart1_Step9_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step9_sub99 = true := by decide +kernel

def stepChunk9 : List BankStep := _p_Chart1_Step9_sub0 ++ _p_Chart1_Step9_sub1 ++ _p_Chart1_Step9_sub2 ++ _p_Chart1_Step9_sub3 ++ _p_Chart1_Step9_sub4 ++ _p_Chart1_Step9_sub5 ++ _p_Chart1_Step9_sub6 ++ _p_Chart1_Step9_sub7 ++ _p_Chart1_Step9_sub8 ++ _p_Chart1_Step9_sub9 ++ _p_Chart1_Step9_sub10 ++ _p_Chart1_Step9_sub11 ++ _p_Chart1_Step9_sub12 ++ _p_Chart1_Step9_sub13 ++ _p_Chart1_Step9_sub14 ++ _p_Chart1_Step9_sub15 ++ _p_Chart1_Step9_sub16 ++ _p_Chart1_Step9_sub17 ++ _p_Chart1_Step9_sub18 ++ _p_Chart1_Step9_sub19 ++ _p_Chart1_Step9_sub20 ++ _p_Chart1_Step9_sub21 ++ _p_Chart1_Step9_sub22 ++ _p_Chart1_Step9_sub23 ++ _p_Chart1_Step9_sub24 ++ _p_Chart1_Step9_sub25 ++ _p_Chart1_Step9_sub26 ++ _p_Chart1_Step9_sub27 ++ _p_Chart1_Step9_sub28 ++ _p_Chart1_Step9_sub29 ++ _p_Chart1_Step9_sub30 ++ _p_Chart1_Step9_sub31 ++ _p_Chart1_Step9_sub32 ++ _p_Chart1_Step9_sub33 ++ _p_Chart1_Step9_sub34 ++ _p_Chart1_Step9_sub35 ++ _p_Chart1_Step9_sub36 ++ _p_Chart1_Step9_sub37 ++ _p_Chart1_Step9_sub38 ++ _p_Chart1_Step9_sub39 ++ _p_Chart1_Step9_sub40 ++ _p_Chart1_Step9_sub41 ++ _p_Chart1_Step9_sub42 ++ _p_Chart1_Step9_sub43 ++ _p_Chart1_Step9_sub44 ++ _p_Chart1_Step9_sub45 ++ _p_Chart1_Step9_sub46 ++ _p_Chart1_Step9_sub47 ++ _p_Chart1_Step9_sub48 ++ _p_Chart1_Step9_sub49 ++ _p_Chart1_Step9_sub50 ++ _p_Chart1_Step9_sub51 ++ _p_Chart1_Step9_sub52 ++ _p_Chart1_Step9_sub53 ++ _p_Chart1_Step9_sub54 ++ _p_Chart1_Step9_sub55 ++ _p_Chart1_Step9_sub56 ++ _p_Chart1_Step9_sub57 ++ _p_Chart1_Step9_sub58 ++ _p_Chart1_Step9_sub59 ++ _p_Chart1_Step9_sub60 ++ _p_Chart1_Step9_sub61 ++ _p_Chart1_Step9_sub62 ++ _p_Chart1_Step9_sub63 ++ _p_Chart1_Step9_sub64 ++ _p_Chart1_Step9_sub65 ++ _p_Chart1_Step9_sub66 ++ _p_Chart1_Step9_sub67 ++ _p_Chart1_Step9_sub68 ++ _p_Chart1_Step9_sub69 ++ _p_Chart1_Step9_sub70 ++ _p_Chart1_Step9_sub71 ++ _p_Chart1_Step9_sub72 ++ _p_Chart1_Step9_sub73 ++ _p_Chart1_Step9_sub74 ++ _p_Chart1_Step9_sub75 ++ _p_Chart1_Step9_sub76 ++ _p_Chart1_Step9_sub77 ++ _p_Chart1_Step9_sub78 ++ _p_Chart1_Step9_sub79 ++ _p_Chart1_Step9_sub80 ++ _p_Chart1_Step9_sub81 ++ _p_Chart1_Step9_sub82 ++ _p_Chart1_Step9_sub83 ++ _p_Chart1_Step9_sub84 ++ _p_Chart1_Step9_sub85 ++ _p_Chart1_Step9_sub86 ++ _p_Chart1_Step9_sub87 ++ _p_Chart1_Step9_sub88 ++ _p_Chart1_Step9_sub89 ++ _p_Chart1_Step9_sub90 ++ _p_Chart1_Step9_sub91 ++ _p_Chart1_Step9_sub92 ++ _p_Chart1_Step9_sub93 ++ _p_Chart1_Step9_sub94 ++ _p_Chart1_Step9_sub95 ++ _p_Chart1_Step9_sub96 ++ _p_Chart1_Step9_sub97 ++ _p_Chart1_Step9_sub98 ++ _p_Chart1_Step9_sub99

theorem step9_ok : checkStepChunk bank (deg3Guards 1) stepChunk9 = true := by
  unfold stepChunk9 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
