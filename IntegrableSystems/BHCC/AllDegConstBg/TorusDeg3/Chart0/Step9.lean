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
  .comb 4204 [(3361,[tN 0 m0]),(3948,[tP 1 m0])],
  .divGuard 4205 4204 0,
  .comb 4206 [(3362,[tN 0 m0]),(3948,[tP 1 m0])],
  .divGuard 4207 4206 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 4208 [(3939,[tN 0 m0]),(3948,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4209 [(3940,[tN 0 m0]),(3948,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4210 [(3941,[tN 0 m0]),(3948,[tP 2 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4211 [(4170,[tN 0 m0]),(3948,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 4212 [(4171,[tN 0 m0]),(3948,[tN 0 (m2 0 1 3 1)])],
  .comb 4213 [(3945,[tN 0 m0]),(3948,[tP 2 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4214 [(3946,[tN 0 m0]),(3948,[tP 2 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4215 [(3947,[tN 0 m0]),(3948,[tP 2 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 4216 [(4177,[tN 0 m0]),(3948,[tP 2 (m2 0 2 3 1)])],
  .comb 4217 [(3808,[tN 0 m0]),(3948,[tN 0 (m2 0 1 1 1)])],
  .comb 4218 [(3951,[tN 0 m0]),(3948,[tN 0 (m2 0 1 1 1)])],
  .comb 4219 [(3125,[tN 0 m0]),(3948,[tP 2 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 4220 [(3514,[tN 0 m0]),(3948,[tP 1 (m1 3 1)])],
  .comb 4221 [(3953,[tN 0 m0]),(3948,[tP 1 (m1 1 1)])],
  .divGuard 4222 4221 0,
  .comb 4223 [(3954,[tN 0 m0]),(3948,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .divGuard 4224 4223 0,
  .comb 4225 [(3955,[tN 0 m0]),(3948,[tN 0 (m2 1 1 2 1)])],
  .comb 4226 [(3956,[tN 0 m0]),(3948,[tP 1 (m2 0 1 1 1)])],
  .comb 4227 [(4191,[tP 1 m0]),(4222,[tP 2 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 4228 [(3418,[tP 1 m0]),(4222,[tP 1 (m1 3 1)])],
  .comb 4229 [(3457,[tP 1 m0]),(4222,[tN 0 (m1 3 1)])],
  .comb 4230 [(4186,[tP 1 m0]),(4222,[tP 1 (m1 2 1)])],
  .comb 4231 [(4187,[tP 1 m0]),(4222,[tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 4232 [(4188,[tP 1 m0]),(4222,[tN 0 (m2 1 1 2 1)])],
  .comb 4233 [(3924,[tP 1 m0]),(4222,[tN 0 (m1 0 1)])],
  .comb 4234 [(4053,[tP 1 m0]),(4222,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4235 [(4109,[tP 1 m0]),(4222,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 4236 [(3717,[tP 1 m0]),(4222,[tN 0 (m2 2 1 3 1)])],
  .comb 4237 [(4196,[tP 1 m0]),(4222,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4238 [(4197,[tP 1 m0]),(4222,[tN 0 (m2 0 1 1 2),tP 2 (m3 0 1 1 1 2 1)])],
  .comb 4239 [(3798,[tP 1 m0]),(4222,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 4240 [(4054,[tP 1 m0]),(4222,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4241 [(3801,[tP 1 m0]),(4222,[tP 1 (m2 1 1 3 1)])],
  .comb 4242 [(3616,[tP 1 m0]),(4222,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4243 [(3721,[tP 1 m0]),(4222,[tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 4244 [(3803,[tP 1 m0]),(4222,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4245 [(3931,[tP 1 m0]),(4222,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4246 [(4198,[tP 1 m0]),(4222,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 4247 [(4202,[tP 1 m0]),(4222,[tN 0 (m3 0 2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 4248 [(4200,[tP 1 m0]),(4222,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4249 [(3608,[tP 1 m0]),(4222,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4250 [(4203,[tP 1 m0]),(4222,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4251 [(4208,[tP 1 m0]),(4222,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 4252 [(4210,[tP 1 m0]),(4222,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4253 [(3720,[tP 1 m0]),(4222,[tP 1 (m2 2 1 3 1)])],
  .comb 4254 [(4074,[tP 1 m0]),(4222,[tP 1 (m2 2 1 3 1)])],
  .comb 4255 [(4075,[tP 1 m0]),(4222,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 4256 [(4024,[tP 1 m0]),(4222,[tP 1 (m2 1 1 3 1)])],
  .comb 4257 [(4213,[tP 1 m0]),(4222,[tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 4258 [(4214,[tP 1 m0]),(4222,[tN 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4259 [(4215,[tP 1 m0]),(4222,[tN 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 4260 [(4079,[tP 1 m0]),(4222,[tP 1 (m2 2 2 3 1)])],
  .comb 4261 [(3949,[tP 1 m0]),(4222,[tN 0 (m2 0 1 2 1)])],
  .comb 4262 [(4217,[tP 1 m0]),(4222,[tN 0 (m2 0 1 1 1)])],
  .comb 4263 [(4189,[tP 1 m0]),(4222,[tN 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 4264 [(4080,[tP 1 m0]),(4222,[tP 1 (m2 1 2 3 1)])],
  .comb 4265 [(4224,[tP 1 m0]),(4222,[tP 1 m0])],
  .divGuard 4266 4265 2,
  .divGuard 4267 4266 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 4268 [(4225,[tP 1 m0]),(4222,[tP 1 (m2 1 1 2 1)])],
  .comb 4269 [(4226,[tP 1 m0]),(4222,[tN 0 (m2 0 1 1 1)])],
  .comb 4270 [(4064,[tN 0 m0]),(4268,[tP 1 (m2 2 1 3 1)])],
  .comb 4271 [(4065,[tN 0 m0]),(4268,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 4272 [(4230,[tN 0 m0]),(4268,[tP 1 (m1 2 1)])],
  .comb 4273 [(4263,[tN 0 m0]),(4268,[tN 0 (m2 2 2 3 1),tN 0 (m2 2 1 3 2)])],
  .comb 4274 [(3497,[tN 0 m0]),(4268,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4275 [(4190,[tN 0 m0]),(4268,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 4276 [(3511,[tN 0 m0]),(4268,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4277 [(4117,[tN 0 m0]),(4268,[tP 1 (m2 0 1 3 1)])],
  .comb 4278 [(3061,[tN 0 m0]),(4268,[tN 0 (m1 3 1)])],
  .comb 4279 [(4257,[tN 0 m0]),(4268,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 4280 [(4248,[tN 0 m0]),(4268,[tP 1 (m2 0 1 2 1)])],
  .comb 4281 [(4201,[tN 0 m0]),(4268,[tN 0 (m2 0 1 1 1)])],
  .comb 4282 [(3402,[tP 1 m0]),(4027,[tP 1 (m1 3 1)])],
  .comb 4283 [(3544,[tP 1 m0]),(4027,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 4284 [(3997,[tP 1 m0]),(4027,[tP 1 (m1 0 1)])],
  .comb 4285 [(3214,[tP 1 m0]),(4027,[tP 1 (m2 0 1 3 1)])],
  .comb 4286 [(3714,[tP 1 m0]),(4027,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4287 [(4150,[tP 1 m0]),(4027,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 4288 [(3965,[tP 1 m0]),(4027,[tP 1 (m2 2 2 3 1)])],
  .comb 4289 [(4155,[tP 1 m0]),(4027,[tP 1 (m2 0 1 1 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4290 [(4237,[tP 1 m0]),(4027,[tP 1 (m2 1 1 2 2)])],
  .comb 4291 [(3704,[tP 1 m0]),(4027,[tP 1 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 4292 [(4157,[tP 1 m0]),(4027,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4293 [(3382,[tP 1 m0]),(4027,[tP 1 m0])],
  .divGuard 4294 4293 0,
  .comb 4295 [(4159,[tP 1 m0]),(4027,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 4296 [(4160,[tP 1 m0]),(4027,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 4297 [(4161,[tP 1 m0]),(4027,[tN 0 (m3 0 2 1 1 2 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4298 [(4163,[tP 1 m0]),(4027,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4299 [(4017,[tP 1 m0]),(4027,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 4300 [(3713,[tP 1 m0]),(4027,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4301 [(4164,[tP 1 m0]),(4027,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4302 [(4166,[tP 1 m0]),(4027,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4303 [(4167,[tP 1 m0]),(4027,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 4304 [(4168,[tP 1 m0]),(4027,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4305 [(3983,[tP 1 m0]),(4027,[tP 1 (m2 1 1 3 1)])],
  .comb 4306 [(3984,[tP 1 m0]),(4027,[tP 1 (m2 0 1 3 1)])],
  .comb 4307 [(4127,[tP 1 m0]),(4027,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 4308 [(4174,[tP 1 m0]),(4027,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4309 [(4175,[tP 1 m0]),(4027,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4310 [(4176,[tP 1 m0]),(4027,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4311 [(4216,[tP 1 m0]),(4027,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 4312 [(3332,[tP 1 m0]),(4027,[tN 0 (m3 0 1 2 1 3 1),tN 0 (m2 0 1 3 2)])],
  .comb 4313 [(3567,[tP 1 m0]),(4027,[tP 1 (m2 1 1 2 1)])],
  .comb 4314 [(4178,[tP 1 m0]),(4027,[tP 1 (m2 1 1 2 1)])],
  .comb 4315 [(4179,[tP 1 m0]),(4027,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 4316 [(4180,[tP 1 m0]),(4027,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4317 [(4046,[tP 1 m0]),(3860,[tN 1 (m2 1 1 3 1)])],
  .comb 4318 [(4048,[tP 1 m0]),(3860,[tP 1 (m1 1 1)])],
  .comb 4319 [(3469,[tP 1 m0]),(3860,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 4320 [(3839,[tP 1 m0]),(3860,[tN 0 (m1 1 1)])],
  .comb 4321 [(3529,[tP 1 m0]),(3860,[tN 0 (m1 0 1)])],
  .comb 4322 [(2807,[tP 1 m0]),(3860,[tP 1 (m1 3 1)])],
  .comb 4323 [(3827,[tP 1 m0]),(3860,[tN 0 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 4324 [(4043,[tP 1 m0]),(3860,[tN 0 (m2 2 1 3 1)])],
  .comb 4325 [(3345,[tP 1 m0]),(3860,[tN 0 (m1 2 1)])],
  .divGuard 4326 4325 1,
  .comb 4327 [(4052,[tP 1 m0]),(3860,[tP 1 (m2 1 1 2 2),tN 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 4328 [(3764,[tP 1 m0]),(3860,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4329 [(3779,[tP 1 m0]),(3860,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4330 [(3811,[tP 1 m0]),(3860,[tP 1 (m2 0 1 3 1)])],
  .comb 4331 [(3748,[tP 1 m0]),(3860,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 4332 [(4240,[tP 1 m0]),(3860,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4333 [(4094,[tP 1 m0]),(3860,[tP 1 (m2 0 1 2 1)])],
  .comb 4334 [(4055,[tP 1 m0]),(3860,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4335 [(4056,[tP 1 m0]),(3860,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 4336 [(4062,[tP 1 m0]),(3860,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 4337 [(3634,[tP 1 m0]),(3860,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 4338 [(3601,[tP 1 m0]),(3860,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 4339 [(3756,[tP 1 m0]),(3860,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 4340 [(3853,[tP 1 m0]),(3860,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 4341 [(4270,[tP 1 m0]),(3860,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 4342 [(3593,[tP 1 m0]),(3860,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 4343 [(4067,[tP 1 m0]),(3860,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 4344 [(4069,[tP 1 m0]),(3860,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 4345 [(4071,[tP 1 m0]),(3860,[tN 0 m0])],
  .divGuard 4346 4345 1,
  .comb 4347 [(3861,[tP 1 m0]),(3860,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 4348 [(4072,[tP 1 m0]),(3860,[tN 0 (m2 1 1 2 1)])],
  .comb 4349 [(4253,[tP 1 m0]),(3860,[tN 0 (m2 0 1 3 1)])],
  .comb 4350 [(4022,[tP 1 m0]),(3860,[tP 1 (m2 0 1 3 1)])],
  .comb 4351 [(4306,[tP 1 m0]),(3860,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 4352 [(4128,[tP 1 m0]),(3860,[tP 1 (m2 0 1 2 1)])],
  .comb 4353 [(4076,[tP 1 m0]),(3860,[tN 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4354 [(4077,[tP 1 m0]),(3860,[tN 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 4355 [(4078,[tP 1 m0]),(3860,[tP 2 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 4356 [(4031,[tP 1 m0]),(3860,[tP 1 (m2 0 1 3 2)])],
  .comb 4357 [(4260,[tP 1 m0]),(3860,[tN 0 (m2 0 1 2 2)])],
  .comb 4358 [(4081,[tP 1 m0]),(3860,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .divGuard 4359 4358 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 4360 [(4082,[tP 1 m0]),(3860,[tP 1 (m1 1 1)])],
  .divGuard 4361 4360 2,
  .comb 4362 [(4083,[tP 1 m0]),(3860,[tP 1 (m2 2 1 3 1)])],
  .comb 4363 [(4084,[tP 1 m0]),(3860,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 4364 [(4085,[tP 1 m0]),(3860,[tN 0 (m2 1 1 2 1)])],
  .comb 4365 [(4088,[tP 1 m0]),(3860,[tN 0 m0])],
  .comb 4366 [(4089,[tP 1 m0]),(3860,[tP 1 (m1 2 1)])],
  .divGuard 4367 4366 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 4368 [(4090,[tP 1 m0]),(3860,[tP 1 (m1 2 1)])],
  .divGuard 4369 4368 3,
  .comb 4370 [(3437,[tN 0 m0]),(3338,[tN 0 (m1 1 1)])],
  .comb 4371 [(4103,[tN 0 m0]),(3338,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 4372 [(3501,[tN 0 m0]),(3338,[tP 1 (m1 1 1)])],
  .comb 4373 [(3959,[tN 0 m0]),(3338,[tN 0 (m1 0 1)])],
  .comb 4374 [(3008,[tN 0 m0]),(3338,[tN 0 (m1 3 1)])],
  .comb 4375 [(3816,[tN 0 m0]),(3338,[tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 4376 [(4100,[tN 0 m0]),(3338,[tP 1 (m2 2 1 3 1)])],
  .comb 4377 [(4107,[tN 0 m0]),(3338,[tP 1 (m2 0 1 1 2),tN 1 (m3 0 1 2 1 3 1)])],
  .comb 4378 [(4288,[tN 0 m0]),(3338,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4379 [(4108,[tN 0 m0]),(3338,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 4380 [(3881,[tN 0 m0]),(3338,[tN 0 (m2 1 1 3 1)])],
  .comb 4381 [(3767,[tN 0 m0]),(3338,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4382 [(4038,[tN 0 m0]),(3338,[tN 0 (m2 1 1 2 1)])],
  .comb 4383 [(3676,[tN 0 m0]),(3338,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 4384 [(3770,[tN 0 m0]),(3338,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4385 [(3968,[tN 0 m0]),(3338,[tP 1 (m1 3 1)])],
  .comb 4386 [(4112,[tN 0 m0]),(3338,[tN 0 (m1 2 1)])],
  .comb 4387 [(4114,[tN 0 m0]),(3338,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 4388 [(4115,[tN 0 m0]),(3338,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 4389 [(4116,[tN 0 m0]),(3338,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 4390 [(3974,[tN 0 m0]),(3338,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 4391 [(4118,[tN 0 m0]),(3338,[tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 4392 [(4120,[tN 0 m0]),(3338,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4393 [(4121,[tN 0 m0]),(3338,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4394 [(4123,[tN 0 m0]),(3338,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4395 [(4125,[tN 0 m0]),(3338,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .divGuard 4396 4395 2,
  .comb 4397 [(4349,[tN 0 m0]),(3338,[tN 0 (m2 1 1 3 1)])],
  .comb 4398 [(4350,[tN 0 m0]),(3338,[tP 1 (m2 1 1 3 1)])],
  .comb 4399 [(3981,[tN 0 m0]),(3338,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 4400 [(4255,[tN 0 m0]),(3338,[tN 0 (m2 1 1 2 1)])],
  .comb 4401 [(4126,[tN 0 m0]),(3338,[tN 0 (m2 0 1 2 1)])],
  .comb 4402 [(4025,[tN 0 m0]),(3338,[tP 1 (m2 1 1 3 1)])],
  .comb 4403 [(4129,[tN 0 m0]),(3338,[tN 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 4404 [(4130,[tN 0 m0]),(3338,[tN 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4405 [(4131,[tN 0 m0]),(3338,[tN 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4406 [(4356,[tN 0 m0]),(3338,[tP 1 (m2 1 1 3 2)])],
  .comb 4407 [(4357,[tN 0 m0]),(3338,[tN 0 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 4408 [(3329,[tN 0 m0]),(3338,[tP 2 (m2 2 1 3 2)])],
  .comb 4409 [(4132,[tN 0 m0]),(3338,[tP 1 (m1 0 1)])],
  .divGuard 4410 4409 2,
  .comb 4411 [(4133,[tN 0 m0]),(3338,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 4412 [(4134,[tN 0 m0]),(3338,[tP 2 (m2 0 1 2 1)])],
  .comb 4413 [(4137,[tN 0 m0]),(3338,[tN 0 (m2 0 1 2 1)])],
  .divGuard 4414 4413 3,
  .comb 4415 [(4138,[tN 0 m0]),(3338,[tN 0 (m2 0 1 2 1),tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .divGuard 4416 4415 3,
  .comb 4417 [(4139,[tN 0 m0]),(3338,[tP 2 (m3 0 1 1 1 3 1)])],
  .comb 4418 [(4093,[tP 1 m0]),(4396,[tN 0 (m1 1 1)])],
  .comb 4419 [(2994,[tP 1 m0]),(4396,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 4420 [(2995,[tP 1 m0]),(4396,[tP 1 (m1 0 1)])],
  .comb 4421 [(4102,[tP 1 m0]),(4396,[tP 1 (m2 0 1 3 1)])],
  .comb 4422 [(4371,[tP 1 m0]),(4396,[tP 1 (m2 0 1 3 1)])],
  .comb 4423 [(3004,[tP 1 m0]),(4396,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 4424 [(4104,[tP 1 m0]),(4396,[tP 1 (m2 0 1 2 1)])],
  .comb 4425 [(4105,[tP 1 m0]),(4396,[tP 1 (m1 0 2)])],
  .comb 4426 [(4097,[tP 1 m0]),(4396,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 4427 [(4374,[tP 1 m0]),(4396,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 4428 [(4106,[tP 1 m0]),(4396,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 2 2 1)])],
  .comb 4429 [(3414,[tP 1 m0]),(4396,[tN 0 (m2 1 1 3 1)])],
  .comb 4430 [(4375,[tP 1 m0]),(4396,[tP 1 (m1 3 1)])],
  .comb 4431 [(3430,[tP 1 m0]),(4396,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 4432 [(4376,[tP 1 m0]),(4396,[tP 1 (m1 2 1),tP 1 (m1 3 1)])],
  .comb 4433 [(3625,[tP 1 m0]),(4396,[tP 1 (m1 1 1)])],
  .comb 4434 [(3344,[tP 1 m0]),(4396,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4435 [(4101,[tP 1 m0]),(4396,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 4436 [(4377,[tP 1 m0]),(4396,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 4437 [(4379,[tP 1 m0]),(4396,[tP 1 (m2 0 2 1 2)])],
  .comb 4438 [(4111,[tP 1 m0]),(4396,[tN 0 (m1 1 1)])],
  .divGuard 4439 4438 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 4440 [(4235,[tP 1 m0]),(4396,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4441 [(4236,[tP 1 m0]),(4396,[tP 1 (m2 1 2 2 1)])],
  .comb 4442 [(4092,[tP 1 m0]),(4396,[tP 1 (m1 0 1)])],
  .comb 4443 [(4333,[tP 1 m0]),(4396,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 4444 [(4096,[tP 1 m0]),(4396,[tP 2 (m3 1 1 2 1 3 2)])],
  .comb 4445 [(4386,[tP 1 m0]),(4396,[tN 0 (m2 0 1 1 1)])],
  .comb 4446 [(4113,[tP 1 m0]),(4396,[tP 1 (m2 0 1 1 1)])],
  .comb 4447 [(4387,[tP 1 m0]),(4396,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 4448 [(4388,[tP 1 m0]),(4396,[tN 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4449 [(4389,[tP 1 m0]),(4396,[tP 2 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4450 [(4277,[tP 1 m0]),(4396,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 4451 [(4278,[tP 1 m0]),(4396,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 4452 [(4391,[tP 1 m0]),(4396,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])],
  .comb 4453 [(4119,[tP 1 m0]),(4396,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1)])],
  .comb 4454 [(3072,[tP 1 m0]),(4396,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 4455 [(3076,[tP 1 m0]),(4396,[tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 4456 [(4392,[tP 1 m0]),(4396,[tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4457 [(4393,[tP 1 m0]),(4396,[tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4458 [(4122,[tP 1 m0]),(4396,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 4459 [(4394,[tP 1 m0]),(4396,[tP 1 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 4460 [(4401,[tP 1 m0]),(4396,[tN 0 (m2 0 2 1 1)])],
  .comb 4461 [(4307,[tP 1 m0]),(4396,[tP 1 (m2 0 2 2 1)])],
  .comb 4462 [(4352,[tP 1 m0]),(4396,[tN 0 (m2 0 2 2 1)])],
  .comb 4463 [(3340,[tP 1 m0]),(4396,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 4464 [(3341,[tP 1 m0]),(4396,[tN 0 (m2 1 1 3 1)])],
  .comb 4465 [(4098,[tP 1 m0]),(4396,[tP 1 (m2 0 1 3 1)])],
  .comb 4466 [(4403,[tP 1 m0]),(4396,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 4467 [(4404,[tP 1 m0]),(4396,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 1 (m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 4468 [(4405,[tP 1 m0]),(4396,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 4469 [(4408,[tP 1 m0]),(4396,[tN 0 (m2 2 2 3 2)])],
  .comb 4470 [(4410,[tP 1 m0]),(4396,[tN 0 (m1 0 1)])],
  .comb 4471 [(4095,[tP 1 m0]),(4396,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 4472 [(4411,[tP 1 m0]),(4396,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4473 [(4412,[tP 1 m0]),(4396,[tN 1 (m3 0 1 1 1 2 1)])],
  .comb 4474 [(4135,[tP 1 m0]),(4396,[tP 1 (m2 0 1 1 1)])],
  .comb 4475 [(4136,[tP 1 m0]),(4396,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 4476 [(2986,[tP 1 m0]),(4396,[tP 1 (m2 0 1 1 1)])],
  .comb 4477 [(4414,[tP 1 m0]),(4396,[tP 1 (m2 0 1 1 1)])],
  .comb 4478 [(4416,[tP 1 m0]),(4396,[tP 1 (m2 0 1 1 1),tN 0 (m2 0 1 2 1)])],
  .comb 4479 [(4417,[tP 1 m0]),(4396,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 4480 [(2935,[tN 0 m0]),(4439,[tN 0 (m1 0 1)])],
  .divGuard 4481 4480 1,
  .comb 4482 [(4442,[tN 0 m0]),(4439,[tP 1 (m1 2 1)])],
  .comb 4483 [(4291,[tN 0 m0]),(4439,[tN 0 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 4484 [(3198,[tN 0 m0]),(4439,[tP 1 (m2 0 1 2 1)])],
  .comb 4485 [(4426,[tN 0 m0]),(4439,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4486 [(4465,[tN 0 m0]),(4439,[tP 1 (m2 2 1 3 1)])],
  .comb 4487 [(4428,[tN 0 m0]),(4439,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 4488 [(3190,[tN 0 m0]),(4439,[tP 1 (m2 1 1 2 1)])],
  .comb 4489 [(3265,[tN 0 m0]),(4439,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 4490 [(3607,[tN 0 m0]),(4439,[tN 0 (m1 2 1)])],
  .comb 4491 [(3962,[tN 0 m0]),(4439,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 4492 [(4435,[tN 0 m0]),(4439,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4493 [(2681,[tN 0 m0]),(4439,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4494 [(3883,[tN 0 m0]),(4463,[tN 0 (m1 1 1)])],
  .comb 4495 [(4399,[tN 0 m0]),(4463,[tP 1 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 4496 [(2565,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4497 [(2610,[tN 0 m0]),(4463,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 4498 [(4321,[tN 0 m0]),(4463,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4499 [(4372,[tN 0 m0]),(4463,[tP 1 (m1 1 2),tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 4500 [(4400,[tN 0 m0]),(4463,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4501 [(4485,[tN 0 m0]),(4463,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 4502 [(3886,[tN 0 m0]),(4463,[tN 0 (m2 2 1 3 1)])],
  .comb 4503 [(4427,[tN 0 m0]),(4463,[tP 1 (m2 2 1 3 1),tN 0 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 4504 [(4487,[tN 0 m0]),(4463,[tN 0 (m3 0 2 2 2 3 1)])],
  .comb 4505 [(4283,[tN 0 m0]),(4463,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 4506 [(4430,[tN 0 m0]),(4463,[tN 0 (m2 2 1 3 2),tP 1 (m1 3 3)])],
  .comb 4507 [(4432,[tN 0 m0]),(4463,[tP 2 (m2 2 1 3 2),tN 0 (m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 4508 [(3888,[tN 0 m0]),(4463,[tP 1 (m2 1 1 3 2)])],
  .comb 4509 [(4491,[tN 0 m0]),(4463,[tN 0 (m2 0 2 3 1)])],
  .comb 4510 [(4434,[tN 0 m0]),(4463,[tP 1 (m2 2 1 3 1)])],
  .comb 4511 [(3819,[tN 0 m0]),(4463,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 4512 [(4328,[tN 0 m0]),(4463,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 4513 [(4003,[tN 0 m0]),(4463,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 4514 [(4378,[tN 0 m0]),(4463,[tN 0 (m2 0 1 1 3),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 4515 [(4482,[tN 0 m0]),(4463,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 4516 [(4441,[tN 0 m0]),(4463,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4517 [(4483,[tN 0 m0]),(4463,[tN 0 (m3 0 1 1 3 3 1)])],
  .comb 4518 [(3927,[tN 0 m0]),(4463,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4519 [(3967,[tN 0 m0]),(4463,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 4520 [(4381,[tN 0 m0]),(4463,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4521 [(4443,[tN 0 m0]),(4463,[tP 1 (m3 1 2 2 1 3 2)])],
  .comb 4522 [(4382,[tN 0 m0]),(4463,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4523 [(4383,[tN 0 m0]),(4463,[tP 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 4524 [(4384,[tN 0 m0]),(4463,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 4525 [(4385,[tN 0 m0]),(4463,[tN 0 (m1 1 2),tP 1 (m1 3 2)])],
  .comb 4526 [(4447,[tN 0 m0]),(4463,[tN 0 (m3 0 1 2 1 3 3)])],
  .comb 4527 [(4448,[tN 0 m0]),(4463,[tN 0 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 4528 [(4449,[tN 0 m0]),(4463,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 4529 [(3973,[tN 0 m0]),(4463,[tP 2 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 2 3 2)])],
  .comb 4530 [(4436,[tN 0 m0]),(4463,[tN 2 (m3 0 1 2 1 3 2)])],
  .comb 4531 [(4489,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 4532 [(4437,[tN 0 m0]),(4463,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4533 [(4440,[tN 0 m0]),(4463,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4534 [(4380,[tN 0 m0]),(4463,[tN 0 (m2 1 1 3 2)])],
  .comb 4535 [(4390,[tN 0 m0]),(4463,[tP 1 (m3 0 1 1 3 3 1),tP 2 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 4536 [(3975,[tN 0 m0]),(4463,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 1 1 3 2)])],
  .comb 4537 [(4453,[tN 0 m0]),(4463,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4538 [(4454,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4539 [(4452,[tN 0 m0]),(4463,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 4540 [(4493,[tN 0 m0]),(4463,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4541 [(4456,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 4542 [(4457,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 4543 [(4458,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 4544 [(4459,[tN 0 m0]),(4463,[tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 4545 [(4397,[tN 0 m0]),(4463,[tN 0 (m2 1 2 3 1)])],
  .comb 4546 [(4305,[tN 0 m0]),(4463,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4547 [(4402,[tN 0 m0]),(4463,[tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 4548 [(4211,[tN 0 m0]),(4463,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 4549 [(4460,[tN 0 m0]),(4463,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 4550 [(4486,[tN 0 m0]),(4463,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 4551 [(4466,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 1 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 4552 [(4467,[tN 0 m0]),(4463,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 4553 [(4468,[tN 0 m0]),(4463,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 4554 [(4406,[tN 0 m0]),(4463,[tP 1 (m2 1 1 3 3)])],
  .comb 4555 [(4311,[tN 0 m0]),(4463,[tN 0 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 4556 [(4407,[tN 0 m0]),(4463,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 4557 [(4469,[tN 0 m0]),(4463,[tN 0 (m2 2 2 3 2),tP 2 (m2 2 1 3 3)])],
  .comb 4558 [(4471,[tN 0 m0]),(4463,[tN 0 (m2 1 2 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 4559 [(4472,[tN 0 m0]),(4463,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 4560 [(4473,[tN 0 m0]),(4463,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 4561 [(4444,[tN 0 m0]),(4463,[tN 0 (m3 1 2 2 1 3 3),tN 1 (m3 1 1 2 1 3 4)])],
  .comb 4562 [(4446,[tN 0 m0]),(4463,[tP 1 (m2 0 1 3 1)])],
  .comb 4563 [(4445,[tN 0 m0]),(4463,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 4564 [(4488,[tN 0 m0]),(4463,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 4565 [(4479,[tN 0 m0]),(4463,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 2 (m3 0 1 1 1 3 2)])],
  .comb 4566 [(4418,[tN 0 m0]),(4207,[tN 0 (m2 1 2 3 1)])],
  .comb 4567 [(4037,[tN 0 m0]),(4207,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .divGuard 4568 4567 2,
  .comb 4569 [(4182,[tN 0 m0]),(4207,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 4570 [(3906,[tN 0 m0]),(4207,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 4571 [(3919,[tN 0 m0]),(4207,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 4572 [(4184,[tN 0 m0]),(4207,[tP 1 (m2 2 1 3 1)])],
  .comb 4573 [(4185,[tN 0 m0]),(4207,[tN 0 (m2 1 1 3 1)])],
  .comb 4574 [(3908,[tN 0 m0]),(4207,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 4575 [(4192,[tN 0 m0]),(4207,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 4576 [(3920,[tN 0 m0]),(4207,[tP 1 (m3 0 2 1 1 2 2),tP 1 (m2 0 2 2 1)])],
  .comb 4577 [(3921,[tN 0 m0]),(4207,[tP 1 (m2 0 1 3 1)])],
  .comb 4578 [(4231,[tN 0 m0]),(4207,[tN 0 (m2 1 1 2 2),tN 0 (m1 2 1)])],
  .comb 4579 [(4232,[tN 0 m0]),(4207,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 4580 [(4193,[tN 0 m0]),(4207,[tP 1 (m1 0 2)])],
  .comb 4581 [(4194,[tN 0 m0]),(4207,[tN 0 (m2 0 1 3 1)])],
  .comb 4582 [(4272,[tN 0 m0]),(4207,[tN 0 (m2 1 1 2 1)])],
  .comb 4583 [(4233,[tN 0 m0]),(4207,[tN 0 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 4584 [(4275,[tN 0 m0]),(4207,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 4585 [(3917,[tN 0 m0]),(4207,[tN 0 (m3 0 1 1 3 2 2)])],
  .comb 4586 [(4532,[tN 0 m0]),(4207,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 4587 [(4156,[tN 0 m0]),(4207,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 4588 [(4290,[tN 0 m0]),(4207,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 4589 [(4518,[tN 0 m0]),(4207,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 4590 [(4238,[tN 0 m0]),(4207,[tN 0 (m2 0 2 1 2),tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 4591 [(4521,[tN 0 m0]),(4207,[tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 4592 [(4522,[tN 0 m0]),(4207,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 4593 [(3929,[tN 0 m0]),(4207,[tN 0 (m1 0 2)])],
  .divGuard 4594 4593 1,
  .divGuard 4595 4594 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 4596 [(4561,[tN 0 m0]),(4207,[tN 0 (m3 1 2 2 2 3 2)])],
  .comb 4597 [(3930,[tN 0 m0]),(4207,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 4598 [(4042,[tN 0 m0]),(4207,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 4599 [(4245,[tN 0 m0]),(4207,[tP 2 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 4600 [(3932,[tN 0 m0]),(4207,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 4601 [(4246,[tN 0 m0]),(4207,[tN 1 (m3 0 2 1 2 3 1)])],
  .comb 4602 [(4199,[tN 0 m0]),(4207,[tN 1 (m3 0 3 1 1 3 1),tN 0 (m3 0 2 1 2 3 1)])],
  .comb 4603 [(4281,[tN 0 m0]),(4207,[tN 0 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk9 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step9_ok : checkStepChunk bank (deg3Guards 0) stepChunk9 = true := by
  unfold stepChunk9 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
