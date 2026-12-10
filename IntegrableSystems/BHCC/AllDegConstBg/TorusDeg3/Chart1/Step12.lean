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
  .comb 5443 [(5079,[tP 1 m0]),(4746,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 5444 [(5167,[tP 1 m0]),(4746,[tP 1 (m3 0 1 1 2 2 2)])],
  .comb 5445 [(5168,[tP 1 m0]),(4746,[tN 0 (m3 0 1 1 3 2 1)])],
  .comb 5446 [(5169,[tP 1 m0]),(4746,[tN 0 (m3 0 1 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 5447 [(4750,[tP 1 m0]),(4746,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 5448 [(4806,[tP 1 m0]),(4746,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5449 [(5172,[tP 1 m0]),(4746,[tN 0 (m1 1 2)])],
  .comb 5450 [(5174,[tP 1 m0]),(4746,[tP 1 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 5451 [(4932,[tP 1 m0]),(4746,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5452 [(5175,[tP 1 m0]),(4746,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 5453 [(5025,[tP 1 m0]),(4746,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 5454 [(4752,[tP 1 m0]),(4746,[tP 1 (m3 0 3 1 1 2 1),tP 1 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 5455 [(4810,[tP 1 m0]),(4746,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5456 [(3262,[tP 1 m0]),(4746,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 5457 [(5180,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5458 [(5026,[tP 1 m0]),(4746,[tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 5459 [(5181,[tP 1 m0]),(4746,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 5460 [(5027,[tP 1 m0]),(4746,[tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5461 [(4755,[tP 1 m0]),(4746,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 5462 [(5182,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 5463 [(5373,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 5464 [(5028,[tP 1 m0]),(4746,[tP 1 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 5465 [(5279,[tP 1 m0]),(4746,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5466 [(5378,[tP 1 m0]),(4746,[tP 1 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 5467 [(5186,[tP 1 m0]),(4746,[tP 1 (m2 0 2 2 1)])],
  .comb 5468 [(5187,[tP 1 m0]),(4746,[tP 1 (m3 1 3 2 1 3 1)])],
  .comb 5469 [(3552,[tP 1 m0]),(4746,[tN 0 (m2 1 1 3 1)])],
  .comb 5470 [(4733,[tP 1 m0]),(4746,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 5471 [(5188,[tP 1 m0]),(4746,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5472 [(5189,[tP 1 m0]),(4746,[tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 5473 [(5190,[tP 1 m0]),(4746,[tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 5474 [(5191,[tP 1 m0]),(4746,[tN 0 (m1 1 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 5475 [(5033,[tP 1 m0]),(4746,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 5476 [(5034,[tP 1 m0]),(4746,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 1 (m4 0 2 1 2 2 1 3 2)])],
  .comb 5477 [(5035,[tP 1 m0]),(4746,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 5478 [(5289,[tP 1 m0]),(4746,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 5479 [(5192,[tP 1 m0]),(4746,[tP 1 (m2 1 2 2 2)])],
  .comb 5480 [(5195,[tP 1 m0]),(4746,[tP 1 (m3 1 1 2 1 3 2),tP 1 (m2 2 2 3 2)])],
  .comb 5481 [(5291,[tP 1 m0]),(4746,[tN 0 (m2 0 1 1 3)])],
  .comb 5482 [(5196,[tP 1 m0]),(4746,[tN 0 (m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 5483 [(4730,[tP 1 m0]),(4746,[tP 1 (m2 1 1 3 1)])],
  .comb 5484 [(5039,[tP 1 m0]),(4746,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5485 [(5040,[tP 1 m0]),(4746,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5486 [(5041,[tP 1 m0]),(4746,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 5487 [(4765,[tP 1 m0]),(4746,[tP 1 (m2 0 1 1 1)])],
  .comb 5488 [(4805,[tP 1 m0]),(4746,[tP 1 (m2 0 1 1 1)])],
  .comb 5489 [(5164,[tP 1 m0]),(4746,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 5490 [(5439,[tP 1 m0]),(5470,[tN 0 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 5491 [(3900,[tP 1 m0]),(5470,[tN 0 (m2 0 2 1 1),tN 0 (m2 0 1 1 2)])],
  .comb 5492 [(3134,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5493 [(5133,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5494 [(5318,[tP 1 m0]),(5470,[tP 1 (m3 0 2 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 5495 [(5002,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5496 [(5406,[tP 1 m0]),(5470,[tN 0 (m3 0 2 2 2 3 4),tN 0 (m3 0 2 2 1 3 1),tP 1 (m2 2 1 3 1)])],
  .comb 5497 [(4607,[tP 1 m0]),(5470,[tP 1 (m3 0 3 2 2 3 3)])],
  .comb 5498 [(5210,[tP 1 m0]),(5470,[tN 0 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 5499 [(5004,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 1 3 3),tP 1 (m2 0 2 3 1)])],
  .comb 5500 [(4435,[tP 1 m0]),(5470,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 5501 [(5006,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 2 3 2),tP 1 (m2 0 2 2 1)])],
  .comb 5502 [(4318,[tP 1 m0]),(5470,[tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 5503 [(5430,[tP 1 m0]),(5470,[tN 0 (m1 2 1)])],
  .comb 5504 [(5435,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 2 3 3)])],
  .comb 5505 [(5436,[tP 1 m0]),(5470,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5506 [(5297,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 5507 [(5484,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 1 2 3 3 4),tP 1 (m4 0 1 1 3 2 1 3 3),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 5508 [(5485,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 2 3 4),tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m2 1 2 3 1)])],
  .comb 5509 [(5486,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m2 1 2 2 1)])],
  .comb 5510 [(5487,[tP 1 m0]),(5470,[tN 0 (m2 0 1 1 1),tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 5511 [(5488,[tP 1 m0]),(5470,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])],
  .comb 5512 [(5204,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 1 2 1 3 3)])],
  .comb 5513 [(4311,[tP 1 m0]),(5470,[tP 1 (m2 0 1 1 1)])],
  .comb 5514 [(5043,[tP 1 m0]),(5470,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 5515 [(3187,[tP 1 m0]),(5470,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5516 [(5408,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5517 [(5413,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 1 2 1 3 3),tP 1 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])],
  .comb 5518 [(4720,[tP 1 m0]),(5470,[tP 1 (m3 0 3 2 2 3 4),tP 1 (m3 0 3 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 5519 [(5414,[tP 1 m0]),(5470,[tN 0 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5520 [(4333,[tP 1 m0]),(5470,[tN 0 (m1 0 2)])],
  .comb 5521 [(5415,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 5522 [(5416,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 1 2 1 3 4),tN 0 (m3 0 1 2 1 3 3),tP 1 (m3 0 1 2 1 3 1),tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 5523 [(5417,[tP 1 m0]),(5470,[tN 0 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5524 [(5418,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 1 2 2 3 3),tP 1 (m2 0 1 2 2),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5525 [(5419,[tP 1 m0]),(5470,[tP 1 (m3 0 1 1 1 2 1),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5526 [(4722,[tP 1 m0]),(5470,[tN 0 (m3 0 3 2 3 3 3),tP 1 (m3 0 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 5527 [(5422,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 5528 [(4724,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 2 2 1 3 3)])],
  .comb 5529 [(5424,[tP 1 m0]),(5470,[tP 1 (m4 0 3 1 1 2 3 3 3),tP 1 (m4 0 2 1 3 2 1 3 2),tN 1 (m4 0 2 1 1 2 2 3 3),tN 0 (m3 0 2 2 4 3 4),tP 2 (m3 0 2 2 1 3 1),tN 0 (m2 2 3 3 1)])],
  .comb 5530 [(5334,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 2 1 2 2 1 3 3),tN 1 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 5531 [(5428,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 2 2 2 3 2),tP 2 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5532 [(5427,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 1 2 4 3 3),tN 0 (m2 1 3 2 1),tP 1 (m2 1 1 2 3)])],
  .comb 5533 [(5335,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 1 2 2 3 3),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5534 [(5336,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 5535 [(5231,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5536 [(5429,[tP 1 m0]),(5470,[tN 0 (m3 0 1 1 3 2 1)])],
  .comb 5537 [(4614,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m2 1 1 2 2)])],
  .comb 5538 [(5013,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 5539 [(5433,[tP 1 m0]),(5470,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5540 [(5014,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5541 [(5161,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 2 3 4)])],
  .comb 5542 [(5198,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 2 2 3 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 5543 [(5434,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5544 [(5440,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 3 3 5),tN 0 (m4 0 2 1 1 2 2 3 4)])],
  .comb 5545 [(5441,[tP 1 m0]),(5470,[tP 1 (m4 0 3 1 1 2 3 3 4),tP 1 (m4 0 2 1 3 2 1 3 3),tN 0 (m4 0 2 1 1 2 3 3 3),tP 2 (m3 0 2 2 2 3 1)])],
  .comb 5546 [(5442,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 1 2 3 3 4),tN 0 (m4 0 3 1 1 2 2 3 3),tP 1 (m3 0 3 2 4 3 4),tN 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 5547 [(5446,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 1 2 3 3 4),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5548 [(5447,[tP 1 m0]),(5470,[tP 1 (m3 0 1 1 3 2 1)])],
  .comb 5549 [(5170,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 5550 [(5448,[tP 1 m0]),(5470,[tN 0 (m3 0 2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 5551 [(5024,[tP 1 m0]),(5470,[tP 1 (m4 0 3 1 2 2 2 3 4),tP 1 (m4 0 3 1 1 2 3 3 4),tN 0 (m4 0 2 1 2 2 1 3 4),tP 2 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 5552 [(4620,[tP 1 m0]),(5470,[tP 1 (m3 0 4 2 3 3 4),tP 2 (m3 0 2 2 2 3 1)])],
  .comb 5553 [(5453,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 2 2 3 3 2),tP 2 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 5554 [(5454,[tP 1 m0]),(5470,[tP 1 (m4 0 3 1 1 2 4 3 3),tN 1 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 5555 [(5086,[tP 1 m0]),(5470,[tN 1 (m3 0 3 2 2 3 1),tN 0 (m3 0 3 2 1 3 2),tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 5556 [(5455,[tP 1 m0]),(5470,[tN 1 (m3 0 3 1 2 2 1),tN 0 (m3 0 2 1 3 2 1)])],
  .comb 5557 [(3259,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5558 [(5456,[tP 1 m0]),(5470,[tN 0 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 5559 [(5458,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 1 2 3 3 5),tN 0 (m4 0 2 1 2 2 2 3 4)])],
  .comb 5560 [(5460,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 1 2 4 3 4),tN 0 (m4 0 2 1 2 2 3 3 3)])],
  .comb 5561 [(5461,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 2 2 3 3 4),tN 1 (m4 0 2 1 2 2 1 3 1),tN 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 5562 [(5464,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 2 2 3 3 4),tN 0 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 4 3 4),tN 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 5563 [(5029,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 5564 [(5465,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 5565 [(5094,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5566 [(5374,[tP 1 m0]),(5470,[tP 1 (m4 0 2 1 1 2 3 3 3),tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 5567 [(5282,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 5568 [(5283,[tP 1 m0]),(5470,[tP 1 (m3 0 3 2 2 3 4)])],
  .comb 5569 [(5376,[tP 1 m0]),(5470,[tN 0 (m3 0 3 2 3 3 3),tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5570 [(5467,[tP 1 m0]),(5470,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 5571 [(5475,[tP 1 m0]),(5470,[tN 0 (m4 0 3 1 2 2 3 3 5),tN 0 (m4 0 3 1 1 2 4 3 5),tN 1 (m4 0 2 1 3 2 2 3 4),tN 1 (m4 0 2 1 1 2 2 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 5572 [(5476,[tP 1 m0]),(5470,[tN 0 (m4 0 4 1 1 2 3 3 5),tN 0 (m4 0 3 1 2 2 3 3 5),tN 1 (m4 0 3 1 2 2 2 3 4),tN 1 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 1 1 3 2 1 3 2)])],
  .comb 5573 [(5477,[tP 1 m0]),(5470,[tN 0 (m4 0 4 1 1 2 4 3 4),tN 0 (m4 0 3 1 2 2 4 3 4),tN 1 (m4 0 3 1 2 2 3 3 3),tN 1 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 1 1 3 2 2 3 1)])],
  .comb 5574 [(5478,[tP 1 m0]),(5470,[tN 0 (m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 5575 [(5383,[tP 1 m0]),(5470,[tP 1 (m4 0 3 1 1 2 3 3 3),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5576 [(5479,[tP 1 m0]),(5470,[tP 1 (m4 0 1 1 2 2 3 3 2)])],
  .comb 5577 [(5480,[tP 1 m0]),(5470,[tN 1 (m4 0 1 1 1 2 2 3 4),tN 0 (m3 0 1 2 2 3 3)])],
  .comb 5578 [(5107,[tN 0 m0]),(5142,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 5579 [(4813,[tP 1 m0]),(3328,[tP 1 (m1 1 1)])],
  .divGuard 5580 5579 0,
  .comb 5581 [(5364,[tP 1 m0]),(3328,[tP 1 (m2 0 1 2 1)])],
  .comb 5582 [(5365,[tP 1 m0]),(3328,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 5583 [(5537,[tP 1 m0]),(3328,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5584 [(5513,[tP 1 m0]),(3328,[tP 1 (m2 1 1 3 1)])],
  .divGuard 5585 5584 0,
  .comb 5586 [(5340,[tP 1 m0]),(3328,[tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 5587 [(3575,[tP 1 m0]),(3328,[tN 0 (m2 0 1 2 1),tP 1 (m2 1 1 2 1)])],
  .comb 5588 [(5377,[tP 1 m0]),(3328,[tP 1 (m2 0 1 2 1)])],
  .comb 5589 [(4561,[tP 1 m0]),(3328,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5590 [(5393,[tP 1 m0]),(3328,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 5591 [(5394,[tP 1 m0]),(3328,[tP 1 (m1 1 1)])],
  .divGuard 5592 5591 0,
  .comb 5593 [(4524,[tP 1 m0]),(3328,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5594 [(5502,[tP 1 m0]),(3328,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 5595 [(5345,[tP 1 m0]),(3328,[tP 1 (m1 2 1)])],
  .comb 5596 [(5379,[tP 1 m0]),(3328,[tN 0 (m2 1 1 2 1)])],
  .comb 5597 [(5351,[tP 1 m0]),(3328,[tP 1 (m2 1 1 2 1)])],
  .comb 5598 [(2701,[tP 1 m0]),(3328,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 5599 [(5321,[tP 1 m0]),(3328,[tP 1 (m2 0 1 1 1)])],
  .comb 5600 [(5327,[tP 1 m0]),(3328,[tP 1 (m1 2 1)])],
  .comb 5601 [(5223,[tP 1 m0]),(3328,[tN 0 (m2 0 1 3 1)])],
  .comb 5602 [(5354,[tP 1 m0]),(3328,[tN 0 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 5603 [(5333,[tP 1 m0]),(3328,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 5604 [(4537,[tP 1 m0]),(3328,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 5605 [(2863,[tP 1 m0]),(3328,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 5606 [(5128,[tN 0 m0]),(5105,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 5607 [(5310,[tN 0 m0]),(5105,[tP 1 (m1 0 1)])],
  .comb 5608 [(2935,[tN 0 m0]),(5105,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5609 [(2987,[tN 0 m0]),(5105,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 5610 [(5209,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 5611 [(5136,[tN 0 m0]),(5105,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 5612 [(5578,[tN 0 m0]),(5105,[tN 0 (m1 1 2),tP 1 (m2 1 1 2 1)])],
  .comb 5613 [(4332,[tN 0 m0]),(5105,[tP 1 (m1 0 2)])],
  .comb 5614 [(4373,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 5615 [(5594,[tN 0 m0]),(5105,[tN 0 (m1 0 3),tN 0 (m2 0 2 1 1)])],
  .comb 5616 [(5137,[tN 0 m0]),(5105,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5617 [(5054,[tN 0 m0]),(5105,[tN 0 (m2 1 1 2 2)])],
  .comb 5618 [(5525,[tN 0 m0]),(5105,[tP 1 (m2 0 2 3 1),tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 5619 [(5141,[tN 0 m0]),(5105,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 5620 [(5143,[tN 0 m0]),(5105,[tN 1 (m3 1 2 2 1 3 1),tP 1 (m2 2 3 3 1)])],
  .comb 5621 [(5144,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 2 2 1),tP 1 (m2 0 1 2 3)])],
  .comb 5622 [(5530,[tN 0 m0]),(5105,[tP 1 (m2 0 3 3 1),tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 5623 [(5531,[tN 0 m0]),(5105,[tN 0 (m2 0 3 2 1),tN 0 (m3 0 2 1 1 2 1)])],
  .comb 5624 [(5147,[tN 0 m0]),(5105,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 5625 [(5534,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5626 [(5535,[tN 0 m0]),(5105,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 5627 [(5536,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 3 2 1)])],
  .comb 5628 [(5362,[tN 0 m0]),(5105,[tP 1 (m2 0 1 2 2)])],
  .comb 5629 [(5432,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 5630 [(5540,[tN 0 m0]),(5105,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 5631 [(5157,[tN 0 m0]),(5105,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5632 [(5158,[tN 0 m0]),(5105,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 5633 [(5160,[tN 0 m0]),(5105,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5634 [(5542,[tN 0 m0]),(5105,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 5635 [(5078,[tN 0 m0]),(5105,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5636 [(5162,[tN 0 m0]),(5105,[tP 2 (m3 1 3 2 1 3 1),tN 0 (m3 1 1 2 3 3 1)])],
  .comb 5637 [(5076,[tN 0 m0]),(5105,[tP 1 (m3 0 3 1 1 3 1),tP 1 (m3 0 2 1 2 3 1)])],
  .comb 5638 [(5201,[tN 0 m0]),(5105,[tP 1 (m3 0 2 1 1 3 2),tP 2 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 5639 [(5445,[tN 0 m0]),(5105,[tP 1 (m3 0 2 1 2 2 1),tP 2 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 5640 [(5443,[tN 0 m0]),(5105,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1)])],
  .comb 5641 [(5444,[tN 0 m0]),(5105,[tN 0 (m3 0 2 1 1 2 2),tN 1 (m3 0 1 1 2 2 2)])],
  .comb 5642 [(4457,[tN 0 m0]),(5105,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 5643 [(4521,[tN 0 m0]),(5105,[tP 1 (m3 0 3 2 1 3 1),tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5644 [(5549,[tN 0 m0]),(5105,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 5645 [(5550,[tN 0 m0]),(5105,[tN 0 (m3 0 2 1 3 2 1),tN 1 (m3 0 1 1 4 2 1)])],
  .comb 5646 [(5083,[tN 0 m0]),(5105,[tP 1 (m3 0 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 5647 [(5452,[tN 0 m0]),(5105,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 5648 [(5555,[tN 0 m0]),(5105,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 5649 [(5556,[tN 0 m0]),(5105,[tN 0 (m3 0 2 1 3 2 1)])],
  .comb 5650 [(5459,[tN 0 m0]),(5105,[tP 1 (m4 0 2 1 1 2 2 3 1),tP 2 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 5651 [(5561,[tN 0 m0]),(5105,[tP 1 (m4 0 3 1 1 2 1 3 1),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 5652 [(5462,[tN 0 m0]),(5105,[tN 0 (m4 0 2 1 2 2 1 3 1),tN 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5653 [(5184,[tN 0 m0]),(5105,[tN 0 (m2 1 2 2 1)])],
  .comb 5654 [(5202,[tN 0 m0]),(5105,[tN 0 (m1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 5655 [(5199,[tN 0 m0]),(5105,[tN 0 (m2 1 2 3 1)])],
  .comb 5656 [(5565,[tN 0 m0]),(5105,[tP 1 (m2 0 2 2 1)])],
  .comb 5657 [(5567,[tN 0 m0]),(5105,[tN 0 (m2 0 2 3 1)])],
  .comb 5658 [(5491,[tN 0 m0]),(5105,[tP 1 (m1 0 3),tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 5659 [(3901,[tN 0 m0]),(5105,[tP 1 (m2 0 2 3 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5660 [(5375,[tN 0 m0]),(5105,[tN 0 (m2 0 1 2 2)])],
  .comb 5661 [(4551,[tN 0 m0]),(5105,[tN 0 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5662 [(5471,[tN 0 m0]),(5105,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 5663 [(5472,[tN 0 m0]),(5105,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 5664 [(5473,[tN 0 m0]),(5105,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 2 (m4 0 1 1 3 2 2 3 1)])],
  .comb 5665 [(5576,[tN 0 m0]),(5105,[tN 1 (m3 0 1 1 1 2 2)])],
  .comb 5666 [(5481,[tN 0 m0]),(5105,[tP 1 (m2 0 2 1 2),tP 2 (m2 0 1 1 3),tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 5667 [(5194,[tN 0 m0]),(5105,[tN 0 (m2 0 2 3 2)])],
  .comb 5668 [(5197,[tN 0 m0]),(5105,[tP 1 (m2 1 2 2 1)])],
  .comb 5669 [(5101,[tN 0 m0]),(5105,[tP 1 (m2 0 2 2 2),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 5670 [(5541,[tN 0 m0]),(5105,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 5671 [(5104,[tN 0 m0]),(5105,[tN 0 m0])],
  .divGuard 5672 5671 1,
  .divGuard 5673 5672 3,
  .comb 5674 [(5543,[tN 0 m0]),(5105,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 5675 [(5511,[tN 0 m0]),(5105,[tN 0 (m2 0 2 1 2),tN 0 (m2 0 1 1 3)])],
  .comb 5676 [(4520,[tN 0 m0]),(5105,[tP 1 (m1 0 2),tP 1 (m2 0 1 1 1)])],
  .comb 5677 [(4517,[tN 0 m0]),(5668,[tN 0 (m2 0 1 2 1)])],
  .comb 5678 [(4518,[tN 0 m0]),(5668,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 5679 [(5342,[tN 0 m0]),(5668,[tP 1 (m1 0 1)])],
  .comb 5680 [(3773,[tN 0 m0]),(5668,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 5681 [(3790,[tN 0 m0]),(5668,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5682 [(5241,[tN 0 m0]),(5668,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 5683 [(5612,[tN 0 m0]),(5668,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 5684 [(5664,[tN 0 m0]),(5668,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5685 [(5636,[tN 0 m0]),(5668,[tP 1 (m2 1 1 3 1)])],
  .comb 5686 [(3714,[tN 0 m0]),(5606,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 5687 [(3730,[tN 0 m0]),(5606,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5688 [(5685,[tN 0 m0]),(5606,[tN 0 (m2 1 1 2 1)])],
  .comb 5689 [(5135,[tN 0 m0]),(5606,[tN 0 (m2 1 1 3 1)])],
  .comb 5690 [(5257,[tN 0 m0]),(5606,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 5691 [(5450,[tN 0 m0]),(5606,[tN 0 (m2 0 1 2 1)])],
  .comb 5692 [(5258,[tN 0 m0]),(5606,[tP 1 (m2 0 1 1 1)])],
  .comb 5693 [(5355,[tN 0 m0]),(5606,[tP 1 (m1 0 1)])],
  .comb 5694 [(5667,[tN 0 m0]),(5606,[tN 0 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 5695 [(5159,[tN 0 m0]),(5606,[tN 0 (m1 2 1)])],
  .comb 5696 [(5125,[tN 0 m0]),(5606,[tP 1 (m1 3 1)])],
  .comb 5697 [(5663,[tN 0 m0]),(5606,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5698 [(5309,[tN 0 m0]),(5286,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 5699 [(5514,[tN 0 m0]),(5286,[tN 0 (m2 2 1 3 1)])],
  .comb 5700 [(2726,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 5701 [(5593,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5702 [(5046,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 5703 [(2793,[tN 0 m0]),(5286,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 5704 [(5497,[tN 0 m0]),(5286,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 5705 [(5248,[tN 0 m0]),(5286,[tN 0 (m1 3 1)])],
  .comb 5706 [(5346,[tN 0 m0]),(5286,[tN 0 (m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 5707 [(5521,[tN 0 m0]),(5286,[tP 1 (m1 3 2)])],
  .comb 5708 [(5618,[tN 0 m0]),(5286,[tP 1 (m1 3 3)])],
  .comb 5709 [(5217,[tN 0 m0]),(5286,[tN 0 (m3 1 1 2 1 3 1),tP 1 (m2 2 2 3 1)])],
  .comb 5710 [(5599,[tN 0 m0]),(5286,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 5711 [(5323,[tN 0 m0]),(5286,[tP 1 (m2 0 1 2 2)])],
  .comb 5712 [(5218,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 2 3 1),tN 0 (m2 2 3 3 1)])],
  .comb 5713 [(5329,[tN 0 m0]),(5286,[tN 1 (m3 1 1 2 1 3 1),tP 1 (m2 2 2 3 1)])],
  .comb 5714 [(5601,[tN 0 m0]),(5286,[tN 0 (m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 5715 [(5326,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5716 [(5600,[tN 0 m0]),(5286,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5717 [(5349,[tN 0 m0]),(5286,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 5718 [(5330,[tN 0 m0]),(5286,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 5719 [(5332,[tN 0 m0]),(5286,[tP 1 (m2 1 1 3 1)])],
  .comb 5720 [(5226,[tN 0 m0]),(5286,[tN 0 (m2 0 1 3 1)])],
  .comb 5721 [(5622,[tN 0 m0]),(5286,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 5722 [(5426,[tN 0 m0]),(5286,[tP 1 (m2 0 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 5723 [(5624,[tN 0 m0]),(5286,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 5724 [(5626,[tN 0 m0]),(5286,[tP 1 (m1 2 3)])],
  .comb 5725 [(5338,[tN 0 m0]),(5286,[tP 1 (m3 0 1 1 1 2 2),tP 2 (m3 0 1 1 1 3 2)])],
  .comb 5726 [(4717,[tN 0 m0]),(5286,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 5727 [(5236,[tN 0 m0]),(5286,[tN 0 (m1 1 1)])],
  .comb 5728 [(5586,[tN 0 m0]),(5286,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 5729 [(5341,[tN 0 m0]),(5286,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5730 [(5237,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 5731 [(5240,[tN 0 m0]),(5286,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5732 [(5682,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 3 3 1)])],
  .comb 5733 [(5679,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 3 3 2)])],
  .comb 5734 [(5348,[tN 0 m0]),(5286,[tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 5735 [(5347,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5736 [(5597,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5737 [(5319,[tN 0 m0]),(5286,[tP 1 (m2 2 2 3 1)])],
  .comb 5738 [(3319,[tN 0 m0]),(5286,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .divGuard 5739 5738 1,
  .comb 5740 [(5598,[tN 0 m0]),(5286,[tP 1 (m2 1 2 3 1)])],
  .comb 5741 [(5331,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5742 [(5255,[tN 0 m0]),(5286,[tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .divGuard 5743 5742 1,
  .comb 5744 [(5256,[tN 0 m0]),(5286,[tN 0 (m1 3 2)])],
  .divGuard 5745 5744 1,
  .comb 5746 [(5690,[tN 0 m0]),(5286,[tN 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 5747 [(5692,[tN 0 m0]),(5286,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 5748 [(5693,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 3 3 2),tP 2 (m3 1 1 2 2 3 3)])],
  .comb 5749 [(5602,[tN 0 m0]),(5286,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 5750 [(5357,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 2 3 2),tN 0 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 5751 [(5358,[tN 0 m0]),(5286,[tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2)])],
  .comb 5752 [(5604,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m3 0 1 1 2 3 3)])],
  .comb 5753 [(5605,[tN 0 m0]),(5286,[tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 5754 [(5360,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 5755 [(5431,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5756 [(5628,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 3 3 1)])],
  .comb 5757 [(5580,[tN 0 m0]),(5286,[tP 1 (m2 1 1 3 1)])],
  .comb 5758 [(5363,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 5759 [(5583,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 5760 [(5267,[tN 0 m0]),(5286,[tP 1 (m1 2 2)])],
  .comb 5761 [(5265,[tN 0 m0]),(5286,[tP 1 (m1 1 2)])],
  .comb 5762 [(5387,[tN 0 m0]),(5286,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 5763 [(5371,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 5764 [(5370,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5765 [(5369,[tN 0 m0]),(5286,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 5766 [(5273,[tN 0 m0]),(5286,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 5767 [(5581,[tN 0 m0]),(5286,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 5768 [(5582,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5769 [(5372,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 5770 [(5463,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 5771 [(5278,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 0 1 2 3 3 1),tN 1 (m3 0 1 2 2 3 2),tN 0 (m3 1 2 2 2 3 1),tP 1 (m3 1 1 2 3 3 1),tP 2 (m3 1 1 2 2 3 2)])],
  .comb 5772 [(5564,[tN 0 m0]),(5286,[tP 1 (m1 2 3)])],
  .comb 5773 [(5407,[tN 0 m0]),(5286,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 5774 [(5659,[tN 0 m0]),(5286,[tP 1 (m2 2 2 3 1),tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 5775 [(5568,[tN 0 m0]),(5286,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 5776 [(5281,[tN 0 m0]),(5286,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5777 [(5588,[tN 0 m0]),(5286,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5778 [(5466,[tN 0 m0]),(5286,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 5779 [(5287,[tN 0 m0]),(5286,[tN 0 m0])],
  .divGuard 5780 5779 1,
  .comb 5781 [(5596,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5782 [(5380,[tN 0 m0]),(5286,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 1 (m4 0 1 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 5783 [(5381,[tN 0 m0]),(5286,[tN 0 (m4 0 2 1 1 2 3 3 1),tN 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 5784 [(5382,[tN 0 m0]),(5286,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 2 (m4 0 2 1 2 2 1 3 2)])],
  .comb 5785 [(5574,[tN 0 m0]),(5286,[tP 1 (m2 2 3 3 1)])],
  .comb 5786 [(5575,[tN 0 m0]),(5286,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 5787 [(5666,[tN 0 m0]),(5286,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 5788 [(5384,[tN 0 m0]),(5286,[tP 1 (m2 0 2 3 2)])],
  .comb 5789 [(5266,[tN 0 m0]),(5286,[tN 0 (m1 0 2)])],
  .divGuard 5790 5789 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 5791 [(5294,[tN 0 m0]),(5286,[tP 1 (m2 2 2 3 1),tP 1 (m2 2 1 3 2)])],
  .comb 5792 [(5296,[tN 0 m0]),(5286,[tP 1 (m1 2 2),tP 1 (m2 2 1 3 1)])],
  .comb 5793 [(5389,[tN 0 m0]),(5286,[tN 0 (m2 2 2 3 2),tN 0 (m2 2 1 3 3)])],
  .comb 5794 [(5298,[tN 0 m0]),(5286,[tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 5795 [(5304,[tN 0 m0]),(5286,[tN 0 (m2 1 2 3 2)])],
  .comb 5796 [(5589,[tN 0 m0]),(5286,[tP 1 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 3 3)])],
  .comb 5797 [(5303,[tN 0 m0]),(5286,[tP 1 (m2 0 2 3 2)])],
  .divGuard 5798 5797 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 5799 [(5590,[tN 0 m0]),(5286,[tN 0 (m2 0 2 3 1)])],
  .comb 5800 [(5592,[tN 0 m0]),(5286,[tP 1 (m2 1 1 3 1)])],
  .comb 5801 [(5395,[tN 0 m0]),(5286,[tN 0 (m2 1 1 2 2)])],
  .comb 5802 [(5396,[tN 0 m0]),(5286,[tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 5803 [(5397,[tN 0 m0]),(5286,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 5804 [(5305,[tN 0 m0]),(5286,[tN 0 m0])],
  .divGuard 5805 5804 1,
  .comb 5806 [(5398,[tN 0 m0]),(5286,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 5807 [(5402,[tN 0 m0]),(5286,[tN 1 (m2 1 1 2 1),tP 2 (m1 2 2)])],
  .comb 5808 [(4964,[tP 1 m0]),(5720,[tN 0 (m1 0 1)])],
  .divGuard 5809 5808 3,
  .comb 5810 [(5788,[tP 1 m0]),(5720,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 5811 [(5810,[tP 1 m0]),(5809,[tN 0 (m2 2 1 3 1)])],
  .comb 5812 [(5519,[tN 0 m0]),(5423,[tN 0 (m1 0 1)])],
  .comb 5813 [(5611,[tN 0 m0]),(5619,[tN 0 m0])],
  .comb 5814 [(5694,[tN 0 m0]),(5696,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 5815 [(5689,[tN 0 m0]),(5696,[tN 0 (m1 1 1)])],
  .divGuard 5816 5815 3,
  .comb 5817 [(5814,[tN 0 m0]),(5816,[tP 1 (m2 0 1 3 1)])],
  .comb 5818 [(3807,[tP 1 m0]),(5509,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 5819 [(3824,[tP 1 m0]),(5509,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 5820 [(5545,[tP 1 m0]),(5509,[tN 0 (m2 2 1 3 1)])],
  .comb 5821 [(5546,[tP 1 m0]),(5509,[tP 1 (m2 0 1 3 1)])],
  .comb 5822 [(4522,[tP 1 m0]),(5509,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 5823 [(4523,[tP 1 m0]),(5509,[tP 1 (m2 0 1 1 1)])],
  .comb 5824 [(5812,[tP 1 m0]),(5509,[tN 0 (m2 0 1 1 1),tP 1 (m2 0 1 2 1)])],
  .comb 5825 [(5701,[tP 1 m0]),(5509,[tN 0 (m1 1 1)])],
  .comb 5826 [(5438,[tP 1 m0]),(5509,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 5827 [(5573,[tP 1 m0]),(5509,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 5828 [(3760,[tN 0 m0]),(5508,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 5829 [(5544,[tN 0 m0]),(5508,[tP 1 (m2 2 1 3 1)])],
  .comb 5830 [(5821,[tN 0 m0]),(5508,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 5831 [(5451,[tN 0 m0]),(5508,[tN 0 (m2 1 1 2 1)])],
  .comb 5832 [(5518,[tN 0 m0]),(5508,[tN 0 (m2 0 1 3 1)])],
  .comb 5833 [(5750,[tN 0 m0]),(5508,[tP 1 (m2 1 1 3 1)])],
  .comb 5834 [(5751,[tN 0 m0]),(5508,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 5835 [(5752,[tN 0 m0]),(5508,[tP 1 (m1 1 1)])],
  .comb 5836 [(5528,[tN 0 m0]),(5508,[tN 0 (m1 3 1)])],
  .comb 5837 [(5504,[tN 0 m0]),(5508,[tP 1 (m1 2 1)])],
  .comb 5838 [(5572,[tN 0 m0]),(5508,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 5839 [(3743,[tN 0 m0]),(5508,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 5840 [(3135,[tP 1 m0]),(5469,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 5841 [(3185,[tP 1 m0]),(5469,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 5842 [(5404,[tP 1 m0]),(5469,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk12 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step12_ok : checkStepChunk bank (deg3Guards 1) stepChunk12 = true := by
  unfold stepChunk12 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
