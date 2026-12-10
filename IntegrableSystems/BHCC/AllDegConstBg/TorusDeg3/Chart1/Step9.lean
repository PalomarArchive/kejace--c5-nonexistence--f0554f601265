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
  .divGuard 4243 4242 2,
  .comb 4244 [(3557,[tP 1 m0]),(4196,[tP 1 (m2 0 1 1 1)])],
  .comb 4245 [(4204,[tP 1 m0]),(4196,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 4246 [(4207,[tP 1 m0]),(4196,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 4247 [(3547,[tP 1 m0]),(4196,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4248 [(4212,[tP 1 m0]),(4196,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4249 [(3555,[tP 1 m0]),(4196,[tP 1 (m1 1 1),tN 0 (m1 2 1)])],
  .comb 4250 [(4200,[tP 1 m0]),(4196,[tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 4251 [(3174,[tP 1 m0]),(4196,[tN 0 (m2 1 1 3 1)])],
  .comb 4252 [(3132,[tP 1 m0]),(4196,[tN 0 (m1 1 1)])],
  .divGuard 4253 4252 2,
  .comb 4254 [(3178,[tP 1 m0]),(4233,[tN 0 (m2 0 1 1 1),tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 4255 [(3702,[tP 1 m0]),(4233,[tP 1 (m1 3 1)])],
  .comb 4256 [(4227,[tP 1 m0]),(4233,[tP 1 (m2 0 1 2 1)])],
  .comb 4257 [(3763,[tP 1 m0]),(4233,[tP 1 (m1 3 1)])],
  .comb 4258 [(4230,[tP 1 m0]),(4233,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 4259 [(3362,[tP 1 m0]),(4233,[tP 1 (m1 2 1)])],
  .comb 4260 [(3154,[tP 1 m0]),(4233,[tN 0 (m1 0 1)])],
  .comb 4261 [(4024,[tP 1 m0]),(4233,[tN 0 (m1 1 2)])],
  .comb 4262 [(4044,[tP 1 m0]),(4233,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 4263 [(4061,[tP 1 m0]),(4233,[tN 0 (m2 1 2 3 1)])],
  .comb 4264 [(4012,[tP 1 m0]),(4233,[tP 1 (m2 1 1 3 1)])],
  .comb 4265 [(4077,[tP 1 m0]),(4233,[tP 1 (m2 0 1 1 2),tN 0 (m2 1 2 2 1)])],
  .comb 4266 [(3673,[tP 1 m0]),(4233,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .divGuard 4267 4266 1,
  .divGuard 4268 4267 2,
  .comb 4269 [(3906,[tP 1 m0]),(4233,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4270 [(4002,[tP 1 m0]),(4233,[tP 2 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 4271 [(4016,[tP 1 m0]),(4233,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4272 [(4017,[tP 1 m0]),(4233,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 4273 [(4003,[tP 1 m0]),(4233,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4274 [(4085,[tP 1 m0]),(4233,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 4275 [(4018,[tP 1 m0]),(4233,[tP 1 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 4276 [(4005,[tP 1 m0]),(4233,[tP 1 (m1 1 1)])],
  .comb 4277 [(3999,[tP 1 m0]),(4233,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4278 [(4080,[tP 1 m0]),(4233,[tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 4279 [(4014,[tP 1 m0]),(4233,[tP 1 (m4 0 2 1 1 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4280 [(4015,[tP 1 m0]),(4233,[tN 0 (m2 1 1 3 1)])],
  .comb 4281 [(3986,[tP 1 m0]),(4233,[tP 1 (m2 2 1 3 1)])],
  .comb 4282 [(4037,[tP 1 m0]),(4233,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 4283 [(3538,[tP 1 m0]),(4233,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4284 [(3539,[tP 1 m0]),(4233,[tP 2 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4285 [(3303,[tP 1 m0]),(4233,[tP 2 (m4 0 2 1 2 2 1 3 1)])],
  .comb 4286 [(3330,[tP 1 m0]),(4233,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 4287 [(4007,[tP 1 m0]),(4233,[tN 0 (m2 0 1 1 1)])],
  .comb 4288 [(4019,[tP 1 m0]),(4233,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4289 [(4021,[tP 1 m0]),(4233,[tP 1 (m1 1 2)])],
  .comb 4290 [(4248,[tP 1 m0]),(4233,[tN 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 4291 [(3406,[tP 1 m0]),(4233,[tP 1 (m2 0 1 2 1)])],
  .comb 4292 [(3407,[tP 1 m0]),(4233,[tP 1 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])],
  .comb 4293 [(3676,[tP 1 m0]),(4268,[tP 1 (m1 0 1)])],
  .divGuard 4294 4293 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 4295 [(3984,[tP 1 m0]),(4268,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4296 [(3663,[tP 1 m0]),(4268,[tN 0 (m2 0 1 3 1)])],
  .comb 4297 [(4221,[tP 1 m0]),(4268,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4298 [(4222,[tP 1 m0]),(4268,[tP 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .divGuard 4299 4298 0,
  .comb 4300 [(3683,[tP 1 m0]),(4268,[tN 0 (m2 1 1 3 1)])],
  .comb 4301 [(3675,[tP 1 m0]),(4268,[tP 2 (m3 0 1 1 2 3 1)])],
  .comb 4302 [(4245,[tP 1 m0]),(4268,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 4303 [(4225,[tP 1 m0]),(4268,[tN 0 (m2 0 1 3 1)])],
  .comb 4304 [(4246,[tP 1 m0]),(4268,[tP 1 (m2 1 1 2 1)])],
  .comb 4305 [(3890,[tP 1 m0]),(4268,[tP 1 (m1 3 1)])],
  .comb 4306 [(4256,[tP 1 m0]),(4268,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 4307 [(4258,[tP 1 m0]),(4268,[tN 0 (m1 0 1)])],
  .comb 4308 [(4290,[tP 1 m0]),(4268,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4309 [(4234,[tP 1 m0]),(4268,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4310 [(3970,[tP 1 m0]),(4294,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 4311 [(3410,[tP 1 m0]),(4294,[tP 1 (m2 1 1 3 1)])],
  .comb 4312 [(3173,[tP 1 m0]),(4294,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4313 [(3192,[tP 1 m0]),(4294,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4314 [(3848,[tP 1 m0]),(4294,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 4315 [(3343,[tP 1 m0]),(4294,[tP 1 (m1 1 1)])],
  .divGuard 4316 4315 0,
  .comb 4317 [(3245,[tP 1 m0]),(4294,[tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4318 [(3907,[tP 1 m0]),(4294,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 4319 [(3862,[tP 1 m0]),(4294,[tN 0 (m2 0 1 3 1)])],
  .comb 4320 [(3206,[tP 1 m0]),(4294,[tP 1 (m2 0 1 1 1)])],
  .comb 4321 [(3120,[tP 1 m0]),(4294,[tN 0 (m1 1 1)])],
  .comb 4322 [(4307,[tP 1 m0]),(4294,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 4323 [(3312,[tP 1 m0]),(4294,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 4324 [(3588,[tP 1 m0]),(4294,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4325 [(3255,[tP 1 m0]),(4294,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 4326 [(3583,[tP 1 m0]),(4294,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 4327 [(4124,[tN 0 m0]),(4316,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4328 [(3409,[tN 0 m0]),(4316,[tN 0 (m1 3 1)])],
  .comb 4329 [(2971,[tN 0 m0]),(4316,[tN 0 (m2 2 1 3 1)])],
  .comb 4330 [(3038,[tN 0 m0]),(4316,[tP 2 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 4331 [(4313,[tN 0 m0]),(4316,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4332 [(4314,[tN 0 m0]),(4316,[tP 1 (m2 1 1 3 1)])],
  .comb 4333 [(4319,[tN 0 m0]),(4316,[tN 0 (m2 0 1 3 1)])],
  .comb 4334 [(4320,[tN 0 m0]),(4316,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 4335 [(4231,[tN 0 m0]),(4316,[tN 0 (m1 2 1)])],
  .comb 4336 [(3052,[tN 0 m0]),(4316,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4337 [(4323,[tN 0 m0]),(4316,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 4338 [(4324,[tN 0 m0]),(4316,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 4339 [(4261,[tN 0 m0]),(4316,[tP 1 (m1 0 1)])],
  .comb 4340 [(4326,[tN 0 m0]),(4316,[tP 1 (m1 1 1)])],
  .comb 4341 [(4254,[tN 0 m0]),(4286,[tN 1 (m2 0 1 2 1)])],
  .comb 4342 [(3740,[tN 0 m0]),(4286,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 4343 [(4334,[tN 0 m0]),(4286,[tN 0 (m1 0 1)])],
  .comb 4344 [(3764,[tN 0 m0]),(4286,[tN 0 (m1 3 1)])],
  .comb 4345 [(4259,[tN 0 m0]),(4286,[tP 1 (m1 2 1)])],
  .comb 4346 [(3363,[tN 0 m0]),(4286,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 4347 [(4076,[tN 0 m0]),(4286,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4348 [(4265,[tN 0 m0]),(4286,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4349 [(4084,[tN 0 m0]),(4286,[tN 1 (m3 0 1 1 2 3 1)])],
  .comb 4350 [(4272,[tN 0 m0]),(4286,[tN 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 4351 [(4273,[tN 0 m0]),(4286,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4352 [(4274,[tN 0 m0]),(4286,[tP 2 (m3 0 1 1 2 2 1)])],
  .comb 4353 [(4275,[tN 0 m0]),(4286,[tP 2 (m3 0 2 1 1 2 1)])],
  .comb 4354 [(4277,[tN 0 m0]),(4286,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 4355 [(4278,[tN 0 m0]),(4286,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4356 [(4279,[tN 0 m0]),(4286,[tP 2 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4357 [(3973,[tN 0 m0]),(4286,[tP 1 (m2 1 1 3 1)])],
  .comb 4358 [(4142,[tN 0 m0]),(4286,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 4359 [(4283,[tN 0 m0]),(4286,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4360 [(4284,[tN 0 m0]),(4286,[tP 2 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4361 [(4285,[tN 0 m0]),(4286,[tP 2 (m4 0 2 1 2 2 1 3 1)])],
  .comb 4362 [(3329,[tN 0 m0]),(4286,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .divGuard 4363 4362 1,
  .comb 4364 [(4288,[tN 0 m0]),(4286,[tN 1 (m2 0 2 3 1)])],
  .comb 4365 [(4088,[tN 0 m0]),(4286,[tN 0 (m2 0 1 1 1)])],
  .comb 4366 [(4289,[tN 0 m0]),(4286,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 4367 [(4337,[tN 0 m0]),(4286,[tN 1 (m2 0 2 3 1)])],
  .comb 4368 [(3797,[tN 0 m0]),(4286,[tP 1 (m1 3 1)])],
  .comb 4369 [(3828,[tN 0 m0]),(4286,[tN 0 (m2 0 1 3 1)])],
  .comb 4370 [(4291,[tN 0 m0]),(4286,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 4371 [(4292,[tN 0 m0]),(4286,[tP 1 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])],
  .comb 4372 [(4341,[tP 1 m0]),(4363,[tP 1 (m2 0 1 1 1),tP 1 (m2 0 1 2 1)])],
  .comb 4373 [(3701,[tP 1 m0]),(4363,[tP 1 (m1 3 1)])],
  .comb 4374 [(3739,[tP 1 m0]),(4363,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 4375 [(4226,[tP 1 m0]),(4363,[tN 0 (m1 2 1)])],
  .comb 4376 [(4228,[tP 1 m0]),(4363,[tN 0 (m1 2 2)])],
  .comb 4377 [(4335,[tP 1 m0]),(4363,[tN 0 (m2 1 1 2 1)])],
  .comb 4378 [(4346,[tP 1 m0]),(4363,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 4379 [(4260,[tP 1 m0]),(4363,[tN 0 (m1 0 1)])],
  .comb 4380 [(4123,[tP 1 m0]),(4363,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4381 [(3996,[tP 1 m0]),(4363,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4382 [(3997,[tP 1 m0]),(4363,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 4383 [(4347,[tP 1 m0]),(4363,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4384 [(4348,[tP 1 m0]),(4363,[tN 0 (m2 0 1 1 2),tP 2 (m3 0 1 1 1 2 1)])],
  .comb 4385 [(4078,[tP 1 m0]),(4363,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4386 [(4079,[tP 1 m0]),(4363,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 4387 [(4081,[tP 1 m0]),(4363,[tP 1 (m2 1 1 3 1)])],
  .comb 4388 [(3899,[tP 1 m0]),(4363,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4389 [(4001,[tP 1 m0]),(4363,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4390 [(4083,[tP 1 m0]),(4363,[tN 0 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 4391 [(4270,[tP 1 m0]),(4363,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4392 [(4349,[tP 1 m0]),(4363,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 4393 [(4353,[tP 1 m0]),(4363,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 4394 [(4351,[tP 1 m0]),(4363,[tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 4395 [(4276,[tP 1 m0]),(4363,[tN 0 (m1 2 1)])],
  .comb 4396 [(3891,[tP 1 m0]),(4363,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4397 [(4354,[tP 1 m0]),(4363,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4398 [(4356,[tP 1 m0]),(4363,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 4399 [(4000,[tP 1 m0]),(4363,[tP 1 (m2 2 1 3 1)])],
  .comb 4400 [(4065,[tP 1 m0]),(4363,[tN 0 (m2 2 1 3 1)])],
  .comb 4401 [(4050,[tP 1 m0]),(4363,[tP 1 (m2 1 1 3 1)])],
  .comb 4402 [(4143,[tP 1 m0]),(4363,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 4403 [(4359,[tP 1 m0]),(4363,[tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4404 [(4360,[tP 1 m0]),(4363,[tN 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4405 [(4361,[tP 1 m0]),(4363,[tN 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 4406 [(4054,[tP 1 m0]),(4363,[tP 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 4407 [(4287,[tP 1 m0]),(4363,[tP 1 (m2 0 1 2 1)])],
  .comb 4408 [(4365,[tP 1 m0]),(4363,[tN 0 (m2 0 1 1 1)])],
  .comb 4409 [(4247,[tP 1 m0]),(4363,[tP 2 (m2 2 2 3 1)])],
  .comb 4410 [(4148,[tP 1 m0]),(4363,[tN 0 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 4411 [(4370,[tP 1 m0]),(4363,[tN 0 (m2 0 1 2 1)])],
  .comb 4412 [(4371,[tP 1 m0]),(4363,[tN 1 (m2 0 1 2 1)])],
  .comb 4413 [(4243,[tP 1 m0]),(4253,[tN 0 m0])],
  .divGuard 4414 4413 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 4415 [(4244,[tP 1 m0]),(4253,[tP 1 (m2 0 1 2 1)])],
  .comb 4416 [(3411,[tP 1 m0]),(4253,[tN 0 (m2 0 1 3 1)])],
  .comb 4417 [(4220,[tP 1 m0]),(4253,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4418 [(4064,[tP 1 m0]),(4253,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 4419 [(4223,[tP 1 m0]),(4253,[tN 0 (m2 2 1 3 1)])],
  .comb 4420 [(3403,[tP 1 m0]),(4253,[tP 1 (m2 0 1 3 1)])],
  .comb 4421 [(4224,[tP 1 m0]),(4253,[tP 1 (m2 1 1 3 1)])],
  .comb 4422 [(4375,[tP 1 m0]),(4253,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 4423 [(4376,[tP 1 m0]),(4253,[tP 1 (m1 2 1)])],
  .comb 4424 [(4377,[tP 1 m0]),(4253,[tP 1 (m1 1 1)])],
  .comb 4425 [(4409,[tP 1 m0]),(4253,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4426 [(4239,[tP 1 m0]),(4253,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 4427 [(4232,[tP 1 m0]),(4253,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4428 [(4372,[tN 0 m0]),(4304,[tN 1 (m2 0 2 2 1),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4429 [(4412,[tN 0 m0]),(4304,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4430 [(4416,[tN 0 m0]),(4304,[tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 4431 [(3415,[tN 0 m0]),(4304,[tP 1 (m2 0 1 3 1)])],
  .comb 4432 [(3347,[tN 0 m0]),(4304,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4433 [(3420,[tN 0 m0]),(4304,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4434 [(3776,[tN 0 m0]),(4304,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 4435 [(4255,[tN 0 m0]),(4304,[tP 1 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 4436 [(3798,[tN 0 m0]),(4304,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 4437 [(4342,[tN 0 m0]),(4304,[tP 1 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 4438 [(3772,[tN 0 m0]),(4304,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 4439 [(3876,[tN 0 m0]),(4304,[tP 1 (m2 0 2 3 1)])],
  .comb 4440 [(4343,[tN 0 m0]),(4304,[tN 0 (m1 0 2),tP 1 (m2 0 1 1 1)])],
  .comb 4441 [(4395,[tN 0 m0]),(4304,[tN 0 (m2 0 1 2 1)])],
  .comb 4442 [(4427,[tN 0 m0]),(4304,[tP 1 (m3 0 2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 4443 [(4403,[tN 0 m0]),(4304,[tP 2 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 4444 [(4339,[tN 0 m0]),(4304,[tN 0 (m1 1 3)])],
  .comb 4445 [(4262,[tN 0 m0]),(4304,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4446 [(4263,[tN 0 m0]),(4304,[tP 1 (m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 4447 [(4327,[tN 0 m0]),(4304,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4448 [(4383,[tN 0 m0]),(4304,[tP 2 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 4449 [(4264,[tN 0 m0]),(4304,[tN 0 (m2 1 2 3 1)])],
  .comb 4450 [(4384,[tN 0 m0]),(4304,[tP 2 (m3 0 2 1 1 2 1),tN 0 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 4451 [(4235,[tN 0 m0]),(4304,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4452 [(4236,[tN 0 m0]),(4304,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4453 [(4418,[tN 0 m0]),(4304,[tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4454 [(4405,[tN 0 m0]),(4304,[tP 2 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 4455 [(4330,[tN 0 m0]),(4304,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4456 [(4269,[tN 0 m0]),(4304,[tP 1 (m3 1 1 2 1 3 3)])],
  .comb 4457 [(4238,[tN 0 m0]),(4304,[tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 4458 [(4391,[tN 0 m0]),(4304,[tN 1 (m3 0 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 4459 [(4271,[tN 0 m0]),(4304,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4460 [(4392,[tN 0 m0]),(4304,[tN 1 (m3 0 2 1 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4461 [(4350,[tN 0 m0]),(4304,[tN 1 (m3 0 3 1 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 1 3 3 1)])],
  .comb 4462 [(3874,[tN 0 m0]),(4304,[tN 0 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 4463 [(4352,[tN 0 m0]),(4304,[tP 2 (m3 0 2 1 2 2 1)])],
  .comb 4464 [(4393,[tN 0 m0]),(4304,[tP 2 (m3 0 3 1 1 2 1),tN 0 (m3 0 1 1 3 2 1)])],
  .comb 4465 [(4404,[tN 0 m0]),(4304,[tP 2 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 4466 [(4240,[tN 0 m0]),(4304,[tN 0 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 4467 [(4408,[tN 0 m0]),(4304,[tN 0 (m2 0 2 1 1)])],
  .comb 4468 [(4355,[tN 0 m0]),(4304,[tN 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4469 [(4398,[tN 0 m0]),(4304,[tP 2 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 4470 [(4358,[tN 0 m0]),(4304,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 4471 [(4280,[tN 0 m0]),(4304,[tP 1 (m2 1 2 3 1)])],
  .comb 4472 [(4367,[tN 0 m0]),(4304,[tN 1 (m2 0 3 3 1),tP 1 (m3 0 2 1 1 3 1)])],
  .comb 4473 [(4282,[tN 0 m0]),(4304,[tP 1 (m2 0 1 3 2)])],
  .comb 4474 [(3873,[tN 0 m0]),(4304,[tN 0 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 4475 [(4364,[tN 0 m0]),(4304,[tN 1 (m2 0 3 3 1),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 4476 [(4407,[tN 0 m0]),(4304,[tP 1 (m2 0 2 2 1)])],
  .comb 4477 [(4425,[tN 0 m0]),(4304,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4478 [(4308,[tN 0 m0]),(4304,[tP 1 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 4479 [(4366,[tN 0 m0]),(4304,[tP 1 (m1 1 3)])],
  .comb 4480 [(4251,[tN 0 m0]),(4304,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 4481 [(4368,[tN 0 m0]),(4304,[tP 1 (m2 0 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 4482 [(4369,[tN 0 m0]),(4304,[tN 0 (m2 0 2 3 1),tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 4483 [(4420,[tN 0 m0]),(4304,[tN 0 (m2 0 3 3 1),tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 2 2 1 3 1)])],
  .comb 4484 [(4411,[tN 0 m0]),(4304,[tP 1 (m2 0 2 2 1)])],
  .comb 4485 [(4428,[tP 1 m0]),(4302,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4486 [(4429,[tP 1 m0]),(4302,[tP 1 (m3 0 1 1 1 2 1),tN 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 4487 [(4328,[tP 1 m0]),(4302,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4488 [(3182,[tP 1 m0]),(4302,[tP 1 (m1 3 1)])],
  .comb 4489 [(3137,[tP 1 m0]),(4302,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4490 [(3845,[tP 1 m0]),(4302,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 4491 [(3188,[tP 1 m0]),(4302,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4492 [(3849,[tP 1 m0]),(4302,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4493 [(3713,[tP 1 m0]),(4302,[tP 1 (m1 3 2)])],
  .comb 4494 [(3908,[tP 1 m0]),(4302,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 4495 [(4422,[tP 1 m0]),(4302,[tN 0 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 4496 [(4424,[tP 1 m0]),(4302,[tP 1 (m2 1 1 2 2),tN 0 (m1 2 3)])],
  .comb 4497 [(4423,[tP 1 m0]),(4302,[tN 0 (m2 1 1 2 2),tP 1 (m1 2 3)])],
  .comb 4498 [(4442,[tP 1 m0]),(4302,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 4499 [(4338,[tP 1 m0]),(4302,[tP 1 (m3 0 1 1 3 2 2)])],
  .comb 4500 [(4309,[tP 1 m0]),(4302,[tP 1 (m2 0 1 2 1)])],
  .comb 4501 [(4380,[tP 1 m0]),(4302,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4502 [(4445,[tP 1 m0]),(4302,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 4503 [(4381,[tP 1 m0]),(4302,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 4504 [(4382,[tP 1 m0]),(4302,[tP 1 (m2 2 2 3 1)])],
  .comb 4505 [(4446,[tP 1 m0]),(4302,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4506 [(4447,[tP 1 m0]),(4302,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 4507 [(4448,[tP 1 m0]),(4302,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4508 [(4310,[tP 1 m0]),(4302,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4509 [(4295,[tP 1 m0]),(4302,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4510 [(4449,[tP 1 m0]),(4302,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 4511 [(4450,[tP 1 m0]),(4302,[tP 3 (m3 0 1 1 1 2 2)])],
  .comb 4512 [(4385,[tP 1 m0]),(4302,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4513 [(4386,[tP 1 m0]),(4302,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4514 [(4453,[tP 1 m0]),(4302,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 4515 [(4454,[tP 1 m0]),(4302,[tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 4516 [(4388,[tP 1 m0]),(4302,[tN 1 (m3 1 1 2 2 3 2),tN 1 (m3 1 1 2 1 3 3)])],
  .comb 4517 [(4389,[tP 1 m0]),(4302,[tP 1 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 4518 [(4390,[tP 1 m0]),(4302,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 4519 [(4455,[tP 1 m0]),(4302,[tN 1 (m3 1 2 2 3 3 1),tN 1 (m3 1 1 2 4 3 1),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 4520 [(3905,[tP 1 m0]),(4302,[tN 0 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 4521 [(4456,[tP 1 m0]),(4302,[tN 1 (m3 0 1 2 2 3 2),tN 1 (m3 0 1 2 1 3 3)])],
  .comb 4522 [(4458,[tP 1 m0]),(4302,[tP 2 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 1 2 3 2),tN 0 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 4523 [(4459,[tP 1 m0]),(4302,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2)])],
  .comb 4524 [(4317,[tP 1 m0]),(4302,[tN 1 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4525 [(4460,[tP 1 m0]),(4302,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4526 [(4461,[tP 1 m0]),(4302,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 4527 [(4301,[tP 1 m0]),(4302,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4528 [(4394,[tP 1 m0]),(4302,[tN 0 (m3 0 1 1 1 2 3)])],
  .comb 4529 [(4463,[tP 1 m0]),(4302,[tP 1 (m3 0 1 1 2 2 2)])],
  .comb 4530 [(4441,[tP 1 m0]),(4302,[tP 1 (m1 1 2),tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .divGuard 4531 4530 2,
  .comb 4532 [(4464,[tP 1 m0]),(4302,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 4533 [(4465,[tP 1 m0]),(4302,[tN 1 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 4534 [(4396,[tP 1 m0]),(4302,[tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 4535 [(4321,[tP 1 m0]),(4302,[tP 1 (m2 1 2 2 1)])],
  .comb 4536 [(4336,[tP 1 m0]),(4302,[tN 0 (m3 1 2 2 2 3 2),tN 0 (m3 1 1 2 3 3 2)])],
  .comb 4537 [(4325,[tP 1 m0]),(4302,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4538 [(4340,[tP 1 m0]),(4302,[tN 0 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 4539 [(4414,[tP 1 m0]),(4302,[tN 0 (m1 1 1)])],
  .comb 4540 [(4467,[tP 1 m0]),(4302,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4541 [(4479,[tP 1 m0]),(4302,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 4542 [(4475,[tP 1 m0]),(4302,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 4543 [(4468,[tP 1 m0]),(4302,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4544 [(4469,[tP 1 m0]),(4302,[tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4545 [(4397,[tP 1 m0]),(4302,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4546 [(4399,[tP 1 m0]),(4302,[tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 4547 [(4400,[tP 1 m0]),(4302,[tP 1 (m2 1 1 3 2)])],
  .comb 4548 [(4402,[tP 1 m0]),(4302,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4549 [(4471,[tP 1 m0]),(4302,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4550 [(4281,[tP 1 m0]),(4302,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 4551 [(3903,[tP 1 m0]),(4302,[tP 1 (m2 2 2 3 1),tP 1 (m2 2 1 3 2)])],
  .comb 4552 [(4387,[tP 1 m0]),(4302,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4553 [(4443,[tP 1 m0]),(4302,[tN 1 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 4554 [(4410,[tP 1 m0]),(4302,[tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 4555 [(4406,[tP 1 m0]),(4302,[tP 1 (m3 1 1 2 2 3 1),tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])],
  .comb 4556 [(4476,[tP 1 m0]),(4302,[tP 1 (m2 0 1 2 2)])],
  .comb 4557 [(4478,[tP 1 m0]),(4302,[tN 0 (m2 0 2 3 2)])],
  .comb 4558 [(4477,[tP 1 m0]),(4302,[tN 1 (m3 1 1 2 2 3 1),tP 2 (m2 2 3 3 1),tP 1 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 4559 [(4472,[tP 1 m0]),(4302,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 4560 [(4329,[tP 1 m0]),(4302,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])],
  .comb 4561 [(4312,[tP 1 m0]),(4302,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 4562 [(4484,[tP 1 m0]),(4302,[tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 4563 [(4541,[tP 1 m0]),(4444,[tP 1 m0])],
  .comb 4564 [(3904,[tP 1 m0]),(4485,[tN 0 (m2 2 1 3 1)])],
  .comb 4565 [(4440,[tP 1 m0]),(4485,[tN 0 (m1 0 1)])],
  .comb 4566 [(4559,[tP 1 m0]),(4485,[tN 0 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 4567 [(3841,[tP 1 m0]),(4485,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4568 [(4515,[tP 1 m0]),(4485,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4569 [(3857,[tP 1 m0]),(4485,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4570 [(4499,[tP 1 m0]),(4485,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 4571 [(4068,[tP 1 m0]),(4485,[tN 0 (m2 1 1 3 1)])],
  .comb 4572 [(3989,[tP 1 m0]),(4485,[tN 0 (m2 0 1 3 1)])],
  .comb 4573 [(3484,[tP 1 m0]),(4485,[tP 1 (m1 3 1)])],
  .comb 4574 [(4529,[tP 1 m0]),(4485,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 4575 [(4532,[tP 1 m0]),(4485,[tP 1 (m2 0 1 2 1)])],
  .comb 4576 [(4038,[tN 0 m0]),(4486,[tP 1 (m2 2 1 3 1)])],
  .comb 4577 [(4133,[tN 0 m0]),(4486,[tN 0 (m2 1 1 3 1)])],
  .comb 4578 [(4495,[tN 0 m0]),(4486,[tN 0 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 4579 [(4558,[tN 0 m0]),(4486,[tN 0 (m2 2 2 3 1),tN 0 (m2 2 1 3 2)])],
  .comb 4580 [(3780,[tN 0 m0]),(4486,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4581 [(4498,[tN 0 m0]),(4486,[tP 1 (m1 2 1)])],
  .comb 4582 [(3794,[tN 0 m0]),(4486,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 4583 [(3872,[tN 0 m0]),(4486,[tP 1 (m2 0 1 3 1)])],
  .comb 4584 [(3247,[tN 0 m0]),(4486,[tN 0 (m1 3 1)])],
  .comb 4585 [(4553,[tN 0 m0]),(4486,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4586 [(4528,[tN 0 m0]),(4486,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 4587 [(4574,[tN 0 m0]),(4486,[tP 1 (m2 0 1 1 1)])],
  .comb 4588 [(3808,[tN 0 m0]),(4562,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4589 [(4306,[tN 0 m0]),(4562,[tP 1 (m2 0 1 2 1)])],
  .comb 4590 [(3822,[tN 0 m0]),(4562,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 4591 [(4557,[tN 0 m0]),(4562,[tP 1 (m3 0 1 2 1 3 1),tP 1 (m2 0 1 3 2)])],
  .comb 4592 [(3892,[tN 0 m0]),(4562,[tP 1 (m2 1 1 3 1)])],
  .comb 4593 [(4055,[tN 0 m0]),(4562,[tN 0 (m2 2 1 3 1)])],
  .comb 4594 [(3979,[tN 0 m0]),(4562,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 4595 [(4500,[tN 0 m0]),(4562,[tP 1 (m1 2 1)])],
  .comb 4596 [(3258,[tN 0 m0]),(4562,[tN 0 (m1 3 1)])],
  .comb 4597 [(4533,[tN 0 m0]),(4562,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4598 [(4586,[tN 0 m0]),(4562,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 4599 [(4575,[tN 0 m0]),(4562,[tP 1 (m2 0 1 1 1)])],
  .comb 4600 [(4591,[tN 0 m0]),(4595,[tP 1 (m2 0 1 3 1)])],
  .comb 4601 [(4589,[tN 0 m0]),(4595,[tP 1 (m1 0 1)])],
  .divGuard 4602 4601 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 4603 [(4600,[tP 1 m0]),(4602,[tN 0 (m2 2 1 3 1)])],
  .comb 4604 [(3140,[tP 1 m0]),(4094,[tP 1 (m1 3 1)])],
  .comb 4605 [(3725,[tP 1 m0]),(4094,[tN 0 (m1 2 1)])],
  .comb 4606 [(2731,[tP 1 m0]),(4094,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 4607 [(3861,[tP 1 m0]),(4094,[tN 0 (m1 0 1)])],
  .comb 4608 [(4095,[tP 1 m0]),(4094,[tN 0 (m2 0 1 3 1)])],
  .comb 4609 [(4098,[tP 1 m0]),(4094,[tP 1 (m2 0 1 2 1)])],
  .comb 4610 [(3977,[tP 1 m0]),(4094,[tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 4611 [(4042,[tP 1 m0]),(4094,[tP 1 (m3 0 1 1 1 2 1),tN 0 (m2 2 2 3 1)])],
  .comb 4612 [(3981,[tP 1 m0]),(4094,[tN 0 (m2 0 1 1 2)])],
  .comb 4613 [(4503,[tP 1 m0]),(4094,[tN 0 (m2 1 1 2 2)])],
  .comb 4614 [(4508,[tP 1 m0]),(4094,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 4615 [(3962,[tP 1 m0]),(4094,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4616 [(4051,[tP 1 m0]),(4094,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4617 [(3974,[tP 1 m0]),(4094,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 4618 [(3886,[tP 1 m0]),(4094,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 4619 [(3965,[tP 1 m0]),(4094,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4620 [(3978,[tP 1 m0]),(4094,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 4621 [(4594,[tP 1 m0]),(4094,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4622 [(3957,[tP 1 m0]),(4094,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 4623 [(4045,[tP 1 m0]),(4094,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4624 [(3896,[tP 1 m0]),(4094,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4625 [(3971,[tP 1 m0]),(4094,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4626 [(4357,[tP 1 m0]),(4094,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 4627 [(4549,[tP 1 m0]),(4094,[tN 0 (m2 0 1 3 1)])],
  .comb 4628 [(3918,[tP 1 m0]),(4094,[tP 1 (m2 0 1 2 1)])],
  .comb 4629 [(3540,[tP 1 m0]),(4094,[tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4630 [(3305,[tP 1 m0]),(4094,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 4631 [(2903,[tP 1 m0]),(4094,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4632 [(4542,[tP 1 m0]),(4094,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4633 [(3170,[tP 1 m0]),(4094,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4634 [(3171,[tP 1 m0]),(4094,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 4635 [(2776,[tP 1 m0]),(4094,[tP 1 (m2 1 1 2 1)])],
  .comb 4636 [(4058,[tN 0 m0]),(4183,[tN 0 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1)])],
  .comb 4637 [(3684,[tN 0 m0]),(4183,[tN 0 (m1 3 1)])],
  .comb 4638 [(3795,[tN 0 m0]),(4183,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 4639 [(2739,[tN 0 m0]),(4183,[tN 0 (m1 0 1)])],
  .comb 4640 [(4184,[tN 0 m0]),(4183,[tP 1 (m2 2 1 3 1)])],
  .comb 4641 [(3947,[tN 0 m0]),(4183,[tP 1 (m2 0 1 2 1)])],
  .comb 4642 [(4185,[tN 0 m0]),(4183,[tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk9 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step9_ok : checkStepChunk bank (deg3Guards 1) stepChunk9 = true := by
  unfold stepChunk9 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
