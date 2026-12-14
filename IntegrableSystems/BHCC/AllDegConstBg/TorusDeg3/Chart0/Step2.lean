module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step2_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step2_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step2_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step2_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step2_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step2_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step2_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step2_sub0 : List BankStep := [
  .divGuard 1404 529 2,
  .divGuard 1405 530 2,
  .divGuard 1406 531 0,
  .divGuard 1407 532 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub0 = true := by decide +kernel

def _p_Chart0_Step2_sub1 : List BankStep := [
  .divGuard 1408 533 1,
  .divGuard 1409 534 1,
  .divGuard 1410 535 0,
  .divGuard 1411 536 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub1 = true := by decide +kernel

def _p_Chart0_Step2_sub2 : List BankStep := [
  .divGuard 1412 537 0,
  .divGuard 1413 538 0,
  .divGuard 1414 539 1,
  .divGuard 1415 540 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub2 = true := by decide +kernel

def _p_Chart0_Step2_sub3 : List BankStep := [
  .divGuard 1416 541 0,
  .divGuard 1417 542 3,
  .divGuard 1418 543 0,
  .divGuard 1419 544 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub3 = true := by decide +kernel

def _p_Chart0_Step2_sub4 : List BankStep := [
  .divGuard 1420 545 2,
  .divGuard 1421 546 0,
  .divGuard 1422 547 1,
  .divGuard 1423 548 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub4 = true := by decide +kernel

def _p_Chart0_Step2_sub5 : List BankStep := [
  .divGuard 1424 549 2,
  .divGuard 1425 550 2,
  .divGuard 1426 551 1,
  .divGuard 1427 552 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub5 = true := by decide +kernel

def _p_Chart0_Step2_sub6 : List BankStep := [
  .divGuard 1428 553 0,
  .divGuard 1429 554 3,
  .divGuard 1430 555 1,
  .divGuard 1431 556 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub6 = true := by decide +kernel

def _p_Chart0_Step2_sub7 : List BankStep := [
  .divGuard 1432 557 0,
  .divGuard 1433 558 2,
  .divGuard 1434 559 0,
  .divGuard 1435 560 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub7 = true := by decide +kernel

def _p_Chart0_Step2_sub8 : List BankStep := [
  .divGuard 1436 561 0,
  .divGuard 1437 562 1,
  .divGuard 1438 563 1,
  .divGuard 1439 1438 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub8 = true := by decide +kernel

def _p_Chart0_Step2_sub9 : List BankStep := [
  .divGuard 1440 564 0,
  .divGuard 1441 1440 1,
  .divGuard 1442 565 2,
  .divGuard 1443 1442 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub9 = true := by decide +kernel

def _p_Chart0_Step2_sub10 : List BankStep := [
  .divGuard 1444 566 1,
  .divGuard 1445 1444 2,
  .divGuard 1446 567 2,
  .divGuard 1447 568 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub10 = true := by decide +kernel

def _p_Chart0_Step2_sub11 : List BankStep := [
  .divGuard 1448 569 3,
  .divGuard 1449 570 0,
  .divGuard 1450 1449 1,
  .divGuard 1451 571 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub11 = true := by decide +kernel

def _p_Chart0_Step2_sub12 : List BankStep := [
  .divGuard 1452 1451 3,
  .divGuard 1453 572 0,
  .divGuard 1454 573 1,
  .divGuard 1455 574 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub12 = true := by decide +kernel

def _p_Chart0_Step2_sub13 : List BankStep := [
  .divGuard 1456 575 3,
  .divGuard 1457 576 1,
  .divGuard 1458 577 1,
  .divGuard 1459 578 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub13 = true := by decide +kernel

def _p_Chart0_Step2_sub14 : List BankStep := [
  .divGuard 1460 579 2,
  .divGuard 1461 580 0,
  .divGuard 1462 581 3,
  .divGuard 1463 582 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub14 = true := by decide +kernel

def _p_Chart0_Step2_sub15 : List BankStep := [
  .divGuard 1464 583 2,
  .divGuard 1465 584 0,
  .divGuard 1466 585 1,
  .divGuard 1467 586 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub15 = true := by decide +kernel

def _p_Chart0_Step2_sub16 : List BankStep := [
  .divGuard 1468 587 0,
  .divGuard 1469 588 1,
  .divGuard 1470 589 2,
  .divGuard 1471 590 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub16 = true := by decide +kernel

def _p_Chart0_Step2_sub17 : List BankStep := [
  .divGuard 1472 591 0,
  .divGuard 1473 592 1,
  .divGuard 1474 593 3,
  .divGuard 1475 594 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub17 = true := by decide +kernel

def _p_Chart0_Step2_sub18 : List BankStep := [
  .divGuard 1476 595 1,
  .divGuard 1477 596 1,
  .divGuard 1478 597 2,
  .comb 1479 [(1164,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub18 = true := by decide +kernel

def _p_Chart0_Step2_sub19 : List BankStep := [
  .comb 1480 [(1166,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 2 1)])],
  .comb 1481 [(1169,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1482 [(1170,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 0 2)])],
  .comb 1483 [(1176,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub19 = true := by decide +kernel

def _p_Chart0_Step2_sub20 : List BankStep := [
  .comb 1484 [(1177,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1485 [(1180,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 2 1)])],
  .divGuard 1486 1485 3,
  .comb 1487 [(1183,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub20 = true := by decide +kernel

def _p_Chart0_Step2_sub21 : List BankStep := [
  .comb 1488 [(943,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1489 [(944,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1490 [(1204,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 3 2)])],
  .comb 1491 [(954,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub21 = true := by decide +kernel

def _p_Chart0_Step2_sub22 : List BankStep := [
  .comb 1492 [(955,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1493 [(345,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 2 3 1)])],
  .comb 1494 [(348,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 3 1)])],
  .comb 1495 [(959,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub22 = true := by decide +kernel

def _p_Chart0_Step2_sub23 : List BankStep := [
  .comb 1496 [(960,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1497 [(1229,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1498 [(1256,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 1 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 3)])],
  .comb 1499 [(1290,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 2 2 1 3 2),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 1 1 2 2 3 2),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub23 = true := by decide +kernel

def _p_Chart0_Step2_sub24 : List BankStep := [
  .comb 1500 [(1300,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 3 3 1)])],
  .comb 1501 [(1301,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 3 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 2 3 1)])],
  .comb 1502 [(779,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 3 2)])],
  .comb 1503 [(1308,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 1 2 2 3 2),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub24 = true := by decide +kernel

def _p_Chart0_Step2_sub25 : List BankStep := [
  .comb 1504 [(1312,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 1)])],
  .comb 1505 [(1313,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 2 2 3 1)])],
  .comb 1506 [(1317,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1507 [(1321,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub25 = true := by decide +kernel

def _p_Chart0_Step2_sub26 : List BankStep := [
  .comb 1508 [(1322,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 3 1 1 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 2 2 1)])],
  .comb 1509 [(797,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 1 2)])],
  .comb 1510 [(1326,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1511 [(1339,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 3 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub26 = true := by decide +kernel

def _p_Chart0_Step2_sub27 : List BankStep := [
  .comb 1512 [(1353,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1513 [(825,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1514 [(827,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1515 [(829,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub27 = true := by decide +kernel

def _p_Chart0_Step2_sub28 : List BankStep := [
  .comb 1516 [(1409,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 3 3 1)])],
  .comb 1517 [(1410,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 1)])],
  .comb 1518 [(1411,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1)])],
  .comb 1519 [(1421,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 1 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub28 = true := by decide +kernel

def _p_Chart0_Step2_sub29 : List BankStep := [
  .comb 1520 [(1422,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 3),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 2 3 1)])],
  .comb 1521 [(1425,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])],
  .comb 1522 [(1426,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 3 1)])],
  .comb 1523 [(1427,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub29 = true := by decide +kernel

def _p_Chart0_Step2_sub30 : List BankStep := [
  .comb 1524 [(1428,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 2 1)])],
  .comb 1525 [(1433,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1526 [(1434,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 3 1)])],
  .comb 1527 [(860,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub30 = true := by decide +kernel

def _p_Chart0_Step2_sub31 : List BankStep := [
  .comb 1528 [(1447,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 1)])],
  .comb 1529 [(1448,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1530 [(1452,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1531 [(870,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub31 = true := by decide +kernel

def _p_Chart0_Step2_sub32 : List BankStep := [
  .comb 1532 [(1465,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 3 3 1)])],
  .comb 1533 [(1466,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 3 3 1)])],
  .comb 1534 [(871,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 1 1)])],
  .comb 1535 [(1467,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 3 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub32 = true := by decide +kernel

def _p_Chart0_Step2_sub33 : List BankStep := [
  .comb 1536 [(1476,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 3 1 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 1 2)])],
  .comb 1537 [(1477,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 3 3 1)])],
  .comb 1538 [(1478,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 3 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 2 2)])],
  .comb 1539 [(600,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub33 = true := by decide +kernel

def _p_Chart0_Step2_sub34 : List BankStep := [
  .comb 1540 [(601,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 2 1 3 1)])],
  .comb 1541 [(602,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 3 1 1)])],
  .comb 1542 [(1113,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0])],
  .comb 1543 [(1125,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub34 = true := by decide +kernel

def _p_Chart0_Step2_sub35 : List BankStep := [
  .comb 1544 [(1133,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0])],
  .comb 1545 [(1137,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(605,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0])],
  .comb 1546 [(1163,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 3 2)])],
  .comb 1547 [(1167,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub35 = true := by decide +kernel

def _p_Chart0_Step2_sub36 : List BankStep := [
  .comb 1548 [(1168,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1549 [(1171,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1550 [(1174,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 1 1)])],
  .comb 1551 [(1175,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub36 = true := by decide +kernel

def _p_Chart0_Step2_sub37 : List BankStep := [
  .comb 1552 [(1190,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1553 [(941,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1554 [(942,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1555 [(1201,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub37 = true := by decide +kernel

def _p_Chart0_Step2_sub38 : List BankStep := [
  .comb 1556 [(945,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1557 [(946,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1558 [(948,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1559 [(949,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub38 = true := by decide +kernel

def _p_Chart0_Step2_sub39 : List BankStep := [
  .comb 1560 [(1208,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 2 2)])],
  .comb 1561 [(342,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 2 1)])],
  .comb 1562 [(1228,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1563 [(1248,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub39 = true := by decide +kernel

def _p_Chart0_Step2_sub40 : List BankStep := [
  .comb 1564 [(1254,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 1 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 3)])],
  .comb 1565 [(1293,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 1 2 2 2 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 1 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 2 3 2)])],
  .comb 1566 [(791,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 1 2)])],
  .comb 1567 [(1316,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub40 = true := by decide +kernel

def _p_Chart0_Step2_sub41 : List BankStep := [
  .comb 1568 [(1323,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1569 [(1324,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 2 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 3 2 1)])],
  .comb 1570 [(1325,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 3 1 1 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 2 2 1)])],
  .comb 1571 [(1338,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 2 2 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub41 = true := by decide +kernel

def _p_Chart0_Step2_sub42 : List BankStep := [
  .comb 1572 [(1340,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 2 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 2 2 1 3 2)])],
  .comb 1573 [(1345,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 2)])],
  .comb 1574 [(1346,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 2 1 3 2)])],
  .comb 1575 [(1352,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub42 = true := by decide +kernel

def _p_Chart0_Step2_sub43 : List BankStep := [
  .comb 1576 [(824,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1577 [(1406,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 1)])],
  .comb 1578 [(1407,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 2)])],
  .comb 1579 [(1408,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub43 = true := by decide +kernel

def _p_Chart0_Step2_sub44 : List BankStep := [
  .comb 1580 [(831,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1581 [(833,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1582 [(1416,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 2)])],
  .comb 1583 [(1418,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub44 = true := by decide +kernel

def _p_Chart0_Step2_sub45 : List BankStep := [
  .comb 1584 [(1519,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 1 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 1)])],
  .comb 1585 [(1523,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1586 [(1524,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 2 1)])],
  .comb 1587 [(1429,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub45 = true := by decide +kernel

def _p_Chart0_Step2_sub46 : List BankStep := [
  .comb 1588 [(1430,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 3 1)])],
  .comb 1589 [(1431,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 2)])],
  .comb 1590 [(857,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 2)])],
  .comb 1591 [(1432,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub46 = true := by decide +kernel

def _p_Chart0_Step2_sub47 : List BankStep := [
  .comb 1592 [(1443,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 3 2)])],
  .comb 1593 [(1445,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1594 [(1446,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1595 [(867,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub47 = true := by decide +kernel

def _p_Chart0_Step2_sub48 : List BankStep := [
  .comb 1596 [(868,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 1 1)])],
  .comb 1597 [(1472,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 2)])],
  .comb 1598 [(1473,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 3 1 1 2 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 2)])],
  .comb 1599 [(1474,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub48 = true := by decide +kernel

def _p_Chart0_Step2_sub49 : List BankStep := [
  .comb 1600 [(1536,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 3 1 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 1 2)])],
  .comb 1601 [(599,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 3 2)])],
  .comb 1602 [(1541,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 3 1 1)])],
  .comb 1603 [(603,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub49 = true := by decide +kernel

def _p_Chart0_Step2_sub50 : List BankStep := [
  .comb 1604 [(1067,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])],
  .comb 1605 [(1098,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1606 [(1129,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(607,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0])],
  .comb 1607 [(1160,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub50 = true := by decide +kernel

def _p_Chart0_Step2_sub51 : List BankStep := [
  .comb 1608 [(1161,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 2 2)])],
  .comb 1609 [(1162,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 0 2)])],
  .comb 1610 [(1181,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 3 1)])],
  .comb 1611 [(1182,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub51 = true := by decide +kernel

def _p_Chart0_Step2_sub52 : List BankStep := [
  .comb 1612 [(933,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1613 [(934,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1614 [(1189,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1615 [(936,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub52 = true := by decide +kernel

def _p_Chart0_Step2_sub53 : List BankStep := [
  .comb 1616 [(938,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1617 [(939,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1618 [(940,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1619 [(327,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub53 = true := by decide +kernel

def _p_Chart0_Step2_sub54 : List BankStep := [
  .comb 1620 [(1199,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 2 2)])],
  .comb 1621 [(1200,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 0 2)])],
  .comb 1622 [(1227,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1623 [(1243,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub54 = true := by decide +kernel

def _p_Chart0_Step2_sub55 : List BankStep := [
  .comb 1624 [(1244,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 1)])],
  .comb 1625 [(1245,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 2)])],
  .comb 1626 [(1246,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 1 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 1)])],
  .comb 1627 [(1247,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub55 = true := by decide +kernel

def _p_Chart0_Step2_sub56 : List BankStep := [
  .comb 1628 [(1287,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 1 3 3)])],
  .comb 1629 [(1289,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 2 3 2)])],
  .comb 1630 [(764,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 1 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1631 [(773,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub56 = true := by decide +kernel

def _p_Chart0_Step2_sub57 : List BankStep := [
  .comb 1632 [(1309,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1633 [(1311,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 2 2 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1634 [(1314,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1635 [(1315,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 2 2 1),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 1 1 3 2 1),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub57 = true := by decide +kernel

def _p_Chart0_Step2_sub58 : List BankStep := [
  .comb 1636 [(1347,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1637 [(1348,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 3 2)])],
  .comb 1638 [(1349,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 2 1 3 2)])],
  .comb 1639 [(1350,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub58 = true := by decide +kernel

def _p_Chart0_Step2_sub59 : List BankStep := [
  .comb 1640 [(1351,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 2 2)])],
  .comb 1641 [(1399,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 3)])],
  .comb 1642 [(1402,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 2)])],
  .comb 1643 [(1403,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub59 = true := by decide +kernel

def _p_Chart0_Step2_sub60 : List BankStep := [
  .comb 1644 [(826,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1645 [(830,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1646 [(835,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1647 [(1420,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub60 = true := by decide +kernel

def _p_Chart0_Step2_sub61 : List BankStep := [
  .comb 1648 [(1423,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 2)])],
  .comb 1649 [(1424,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 2 3 1)])],
  .comb 1650 [(854,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 2)])],
  .comb 1651 [(856,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub61 = true := by decide +kernel

def _p_Chart0_Step2_sub62 : List BankStep := [
  .comb 1652 [(1589,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 2)])],
  .comb 1653 [(1591,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 3 1)])],
  .comb 1654 [(1525,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 2)])],
  .comb 1655 [(1526,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub62 = true := by decide +kernel

def _p_Chart0_Step2_sub63 : List BankStep := [
  .comb 1656 [(1437,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 2 3 2)])],
  .comb 1657 [(1439,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 2 2 3 1)])],
  .comb 1658 [(1441,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1659 [(1468,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub63 = true := by decide +kernel

def _p_Chart0_Step2_sub64 : List BankStep := [
  .comb 1660 [(1470,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 3)])],
  .comb 1661 [(1471,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 2 3 2)])],
  .comb 1662 [(1475,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 3)])],
  .comb 1663 [(598,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub64 = true := by decide +kernel

def _p_Chart0_Step2_sub65 : List BankStep := [
  .comb 1664 [(1540,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 2 2)])],
  .comb 1665 [(1603,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 3 2)])],
  .comb 1666 [(1090,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 2)])],
  .comb 1667 [(1094,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 1 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub65 = true := by decide +kernel

def _p_Chart0_Step2_sub66 : List BankStep := [
  .comb 1668 [(1101,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 2 1)])],
  .comb 1669 [(1105,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0])],
  .comb 1670 [(1109,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(609,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0])],
  .comb 1671 [(1156,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub66 = true := by decide +kernel

def _p_Chart0_Step2_sub67 : List BankStep := [
  .comb 1672 [(1157,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 2 2)])],
  .comb 1673 [(1159,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 1 1)])],
  .comb 1674 [(925,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1675 [(926,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub67 = true := by decide +kernel

def _p_Chart0_Step2_sub68 : List BankStep := [
  .comb 1676 [(928,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1677 [(929,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1678 [(930,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1679 [(931,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub68 = true := by decide +kernel

def _p_Chart0_Step2_sub69 : List BankStep := [
  .comb 1680 [(1186,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 1 1)])],
  .divGuard 1681 1680 0,
  .comb 1682 [(1187,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1683 [(1188,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub69 = true := by decide +kernel

def _p_Chart0_Step2_sub70 : List BankStep := [
  .comb 1684 [(1191,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1685 [(322,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 2)])],
  .comb 1686 [(324,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 2)])],
  .comb 1687 [(1197,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub70 = true := by decide +kernel

def _p_Chart0_Step2_sub71 : List BankStep := [
  .comb 1688 [(1226,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1689 [(1239,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 2 3 2)])],
  .comb 1690 [(1240,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 2)])],
  .comb 1691 [(1241,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 3 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub71 = true := by decide +kernel

def _p_Chart0_Step2_sub72 : List BankStep := [
  .comb 1692 [(1265,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 2)])],
  .comb 1693 [(740,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1694 [(746,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 1 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1695 [(749,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 0 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub72 = true := by decide +kernel

def _p_Chart0_Step2_sub73 : List BankStep := [
  .comb 1696 [(1291,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1697 [(1294,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 1 3 3)])],
  .comb 1698 [(1295,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1699 [(1296,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub73 = true := by decide +kernel

def _p_Chart0_Step2_sub74 : List BankStep := [
  .comb 1700 [(1297,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 0 3 1 1 3 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 0 2 1 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1701 [(1298,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1702 [(1299,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1703 [(1302,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub74 = true := by decide +kernel

def _p_Chart0_Step2_sub75 : List BankStep := [
  .comb 1704 [(1303,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 0 3 1 1 2 1),_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 0 2 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 2 2)])],
  .comb 1705 [(1304,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 3)])],
  .comb 1706 [(1305,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 3 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 2)])],
  .comb 1707 [(1341,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub75 = true := by decide +kernel

def _p_Chart0_Step2_sub76 : List BankStep := [
  .comb 1708 [(1342,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 2 3 2)])],
  .comb 1709 [(1343,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 1 (_p_Chart0_Step2_m3 0 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1710 [(1344,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 2 1 2 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 1 2 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 3 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 2)])],
  .comb 1711 [(1398,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub76 = true := by decide +kernel

def _p_Chart0_Step2_sub77 : List BankStep := [
  .comb 1712 [(1401,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 3 3 1)])],
  .comb 1713 [(1405,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 1)])],
  .comb 1714 [(828,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1715 [(832,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub77 = true := by decide +kernel

def _p_Chart0_Step2_sub78 : List BankStep := [
  .comb 1716 [(834,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1717 [(844,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 2)])],
  .comb 1718 [(846,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 2)])],
  .comb 1719 [(847,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub78 = true := by decide +kernel

def _p_Chart0_Step2_sub79 : List BankStep := [
  .comb 1720 [(1520,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1721 [(1648,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 3 2)])],
  .comb 1722 [(1649,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 2 3 1)])],
  .comb 1723 [(1521,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub79 = true := by decide +kernel

def _p_Chart0_Step2_sub80 : List BankStep := [
  .comb 1724 [(1522,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1725 [(1587,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 2)])],
  .comb 1726 [(1588,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 3 1)])],
  .comb 1727 [(1435,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub80 = true := by decide +kernel

def _p_Chart0_Step2_sub81 : List BankStep := [
  .comb 1728 [(1436,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 2 3 1)])],
  .comb 1729 [(1450,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 1 3 1)])],
  .comb 1730 [(1458,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 3 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 2 3 3)])],
  .comb 1731 [(1460,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub81 = true := by decide +kernel

def _p_Chart0_Step2_sub82 : List BankStep := [
  .comb 1732 [(1462,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 2 2 2 3 2)])],
  .comb 1733 [(1662,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 2 3 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 3)])],
  .comb 1734 [(1537,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 2 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 3)])],
  .comb 1735 [(1538,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 3),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub82 = true := by decide +kernel

def _p_Chart0_Step2_sub83 : List BankStep := [
  .comb 1736 [(1663,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 1 3 3)])],
  .comb 1737 [(1601,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 3 2)])],
  .comb 1738 [(1539,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 3)])],
  .comb 1739 [(1055,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub83 = true := by decide +kernel

def _p_Chart0_Step2_sub84 : List BankStep := [
  .comb 1740 [(1063,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 1 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1741 [(1071,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0])],
  .comb 1742 [(1075,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0])],
  .comb 1743 [(1079,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0]),(611,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub84 = true := by decide +kernel

def _p_Chart0_Step2_sub85 : List BankStep := [
  .comb 1744 [(1671,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 3 2)])],
  .comb 1745 [(915,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1746 [(1482,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1747 [(1674,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub85 = true := by decide +kernel

def _p_Chart0_Step2_sub86 : List BankStep := [
  .comb 1748 [(935,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1749 [(328,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 3 2)])],
  .comb 1750 [(1203,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 3 2)])],
  .comb 1751 [(349,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub86 = true := by decide +kernel

def _p_Chart0_Step2_sub87 : List BankStep := [
  .comb 1752 [(1495,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])],
  .comb 1753 [(961,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1754 [(1223,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 1 3 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 3 2)])],
  .comb 1755 [(1249,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub87 = true := by decide +kernel

def _p_Chart0_Step2_sub88 : List BankStep := [
  .comb 1756 [(1251,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1757 [(1258,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1758 [(1259,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 2 1 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 3)])],
  .comb 1759 [(975,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub88 = true := by decide +kernel

def _p_Chart0_Step2_sub89 : List BankStep := [
  .comb 1760 [(776,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 _p_Chart0_Step2_m0])],
  .comb 1761 [(1575,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 3 1)])],
  .comb 1762 [(1359,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 2 1 2 3 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1763 [(820,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub89 = true := by decide +kernel

def _p_Chart0_Step2_sub90 : List BankStep := [
  .comb 1764 [(848,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1765 [(850,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 0 1)])],
  .comb 1766 [(1722,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1767 [(1650,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub90 = true := by decide +kernel

def _p_Chart0_Step2_sub91 : List BankStep := [
  .comb 1768 [(1654,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1769 [(859,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 3 1)])],
  .comb 1770 [(1743,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 2 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 2),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])],
  .comb 1771 [(1545,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(621,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 1 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 2 1),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub91 = true := by decide +kernel

def _p_Chart0_Step2_sub92 : List BankStep := [
  .comb 1772 [(1608,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 2 2)])],
  .comb 1773 [(1547,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 2)])],
  .comb 1774 [(917,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1775 [(927,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub92 = true := by decide +kernel

def _p_Chart0_Step2_sub93 : List BankStep := [
  .comb 1776 [(1615,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 1)])],
  .comb 1777 [(1196,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 2 1)])],
  .comb 1778 [(1556,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 3 1)])],
  .comb 1779 [(1205,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub93 = true := by decide +kernel

def _p_Chart0_Step2_sub94 : List BankStep := [
  .comb 1780 [(951,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1781 [(956,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 1 1 2 1)])],
  .comb 1782 [(346,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 2 3 1)])],
  .comb 1783 [(1215,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 2 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub94 = true := by decide +kernel

def _p_Chart0_Step2_sub95 : List BankStep := [
  .comb 1784 [(1252,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])],
  .comb 1785 [(1267,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 2 3 1)])],
  .comb 1786 [(1268,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 2 1 1 2 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 2 2 1)])],
  .comb 1787 [(1269,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub95 = true := by decide +kernel

def _p_Chart0_Step2_sub96 : List BankStep := [
  .comb 1788 [(972,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 1 2 2 1 3 1)])],
  .comb 1789 [(973,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 1 1 2 2 3 1)])],
  .comb 1790 [(1632,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 1 2 2 3 2),_p_Chart0_Step2_tP 2 (_p_Chart0_Step2_m3 0 1 2 1 3 3)])],
  .comb 1791 [(1506,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub96 = true := by decide +kernel

def _p_Chart0_Step2_sub97 : List BankStep := [
  .comb 1792 [(1360,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m3 0 1 1 2 2 2),_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m4 0 1 1 2 2 1 3 1)])],
  .comb 1793 [(814,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m1 2 1)])],
  .comb 1794 [(840,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m1 2 1)])],
  .divGuard 1795 1794 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub97 = true := by decide +kernel

def _p_Chart0_Step2_sub98 : List BankStep := [
  .comb 1796 [(841,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 2 1 3 1)])],
  .comb 1797 [(843,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 1 1 3 1)])],
  .comb 1798 [(1717,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 1)])],
  .comb 1799 [(1721,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub98 = true := by decide +kernel

def _p_Chart0_Step2_sub99 : List BankStep := [
  .comb 1800 [(1725,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 1 1)])],
  .comb 1801 [(152,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 2 2 3 1)])],
  .comb 1802 [(1669,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(613,[_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 1 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m3 0 1 2 1 3 1),_p_Chart0_Step2_tN 0 (_p_Chart0_Step2_m2 0 1 3 2)])],
  .comb 1803 [(1607,[_p_Chart0_Step2_tN 0 _p_Chart0_Step2_m0]),(615,[_p_Chart0_Step2_tP 1 (_p_Chart0_Step2_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step2_sub99 = true := by decide +kernel

def stepChunk2 : List BankStep := _p_Chart0_Step2_sub0 ++ _p_Chart0_Step2_sub1 ++ _p_Chart0_Step2_sub2 ++ _p_Chart0_Step2_sub3 ++ _p_Chart0_Step2_sub4 ++ _p_Chart0_Step2_sub5 ++ _p_Chart0_Step2_sub6 ++ _p_Chart0_Step2_sub7 ++ _p_Chart0_Step2_sub8 ++ _p_Chart0_Step2_sub9 ++ _p_Chart0_Step2_sub10 ++ _p_Chart0_Step2_sub11 ++ _p_Chart0_Step2_sub12 ++ _p_Chart0_Step2_sub13 ++ _p_Chart0_Step2_sub14 ++ _p_Chart0_Step2_sub15 ++ _p_Chart0_Step2_sub16 ++ _p_Chart0_Step2_sub17 ++ _p_Chart0_Step2_sub18 ++ _p_Chart0_Step2_sub19 ++ _p_Chart0_Step2_sub20 ++ _p_Chart0_Step2_sub21 ++ _p_Chart0_Step2_sub22 ++ _p_Chart0_Step2_sub23 ++ _p_Chart0_Step2_sub24 ++ _p_Chart0_Step2_sub25 ++ _p_Chart0_Step2_sub26 ++ _p_Chart0_Step2_sub27 ++ _p_Chart0_Step2_sub28 ++ _p_Chart0_Step2_sub29 ++ _p_Chart0_Step2_sub30 ++ _p_Chart0_Step2_sub31 ++ _p_Chart0_Step2_sub32 ++ _p_Chart0_Step2_sub33 ++ _p_Chart0_Step2_sub34 ++ _p_Chart0_Step2_sub35 ++ _p_Chart0_Step2_sub36 ++ _p_Chart0_Step2_sub37 ++ _p_Chart0_Step2_sub38 ++ _p_Chart0_Step2_sub39 ++ _p_Chart0_Step2_sub40 ++ _p_Chart0_Step2_sub41 ++ _p_Chart0_Step2_sub42 ++ _p_Chart0_Step2_sub43 ++ _p_Chart0_Step2_sub44 ++ _p_Chart0_Step2_sub45 ++ _p_Chart0_Step2_sub46 ++ _p_Chart0_Step2_sub47 ++ _p_Chart0_Step2_sub48 ++ _p_Chart0_Step2_sub49 ++ _p_Chart0_Step2_sub50 ++ _p_Chart0_Step2_sub51 ++ _p_Chart0_Step2_sub52 ++ _p_Chart0_Step2_sub53 ++ _p_Chart0_Step2_sub54 ++ _p_Chart0_Step2_sub55 ++ _p_Chart0_Step2_sub56 ++ _p_Chart0_Step2_sub57 ++ _p_Chart0_Step2_sub58 ++ _p_Chart0_Step2_sub59 ++ _p_Chart0_Step2_sub60 ++ _p_Chart0_Step2_sub61 ++ _p_Chart0_Step2_sub62 ++ _p_Chart0_Step2_sub63 ++ _p_Chart0_Step2_sub64 ++ _p_Chart0_Step2_sub65 ++ _p_Chart0_Step2_sub66 ++ _p_Chart0_Step2_sub67 ++ _p_Chart0_Step2_sub68 ++ _p_Chart0_Step2_sub69 ++ _p_Chart0_Step2_sub70 ++ _p_Chart0_Step2_sub71 ++ _p_Chart0_Step2_sub72 ++ _p_Chart0_Step2_sub73 ++ _p_Chart0_Step2_sub74 ++ _p_Chart0_Step2_sub75 ++ _p_Chart0_Step2_sub76 ++ _p_Chart0_Step2_sub77 ++ _p_Chart0_Step2_sub78 ++ _p_Chart0_Step2_sub79 ++ _p_Chart0_Step2_sub80 ++ _p_Chart0_Step2_sub81 ++ _p_Chart0_Step2_sub82 ++ _p_Chart0_Step2_sub83 ++ _p_Chart0_Step2_sub84 ++ _p_Chart0_Step2_sub85 ++ _p_Chart0_Step2_sub86 ++ _p_Chart0_Step2_sub87 ++ _p_Chart0_Step2_sub88 ++ _p_Chart0_Step2_sub89 ++ _p_Chart0_Step2_sub90 ++ _p_Chart0_Step2_sub91 ++ _p_Chart0_Step2_sub92 ++ _p_Chart0_Step2_sub93 ++ _p_Chart0_Step2_sub94 ++ _p_Chart0_Step2_sub95 ++ _p_Chart0_Step2_sub96 ++ _p_Chart0_Step2_sub97 ++ _p_Chart0_Step2_sub98 ++ _p_Chart0_Step2_sub99

theorem step2_ok : checkStepChunk bank (deg3Guards 0) stepChunk2 = true := by
  unfold stepChunk2 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
