module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step2_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step2_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step2_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step2_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step2_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step2_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step2_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step2_sub0 : List BankStep := [
  .divGuard 1443 1442 1,
  .divGuard 1444 1443 2,
  .divGuard 1445 1444 2,
  .divGuard 1446 1445 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub0 = true := by decide +kernel

def _p_Chart1_Step2_sub1 : List BankStep := [
  .divGuard 1447 552 0,
  .divGuard 1448 1447 1,
  .divGuard 1449 1448 2,
  .divGuard 1450 1449 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub1 = true := by decide +kernel

def _p_Chart1_Step2_sub2 : List BankStep := [
  .divGuard 1451 1450 3,
  .divGuard 1452 553 0,
  .divGuard 1453 554 0,
  .divGuard 1454 555 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub2 = true := by decide +kernel

def _p_Chart1_Step2_sub3 : List BankStep := [
  .divGuard 1455 556 1,
  .divGuard 1456 557 3,
  .divGuard 1457 558 0,
  .divGuard 1458 559 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub3 = true := by decide +kernel

def _p_Chart1_Step2_sub4 : List BankStep := [
  .divGuard 1459 560 1,
  .divGuard 1460 561 1,
  .divGuard 1461 562 2,
  .divGuard 1462 563 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub4 = true := by decide +kernel

def _p_Chart1_Step2_sub5 : List BankStep := [
  .divGuard 1463 564 2,
  .divGuard 1464 565 3,
  .divGuard 1465 566 1,
  .divGuard 1466 567 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub5 = true := by decide +kernel

def _p_Chart1_Step2_sub6 : List BankStep := [
  .divGuard 1467 568 0,
  .divGuard 1468 569 2,
  .divGuard 1469 570 2,
  .divGuard 1470 571 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub6 = true := by decide +kernel

def _p_Chart1_Step2_sub7 : List BankStep := [
  .divGuard 1471 572 1,
  .divGuard 1472 573 1,
  .divGuard 1473 574 1,
  .divGuard 1474 575 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub7 = true := by decide +kernel

def _p_Chart1_Step2_sub8 : List BankStep := [
  .divGuard 1475 576 1,
  .divGuard 1476 577 0,
  .divGuard 1477 578 0,
  .divGuard 1478 579 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub8 = true := by decide +kernel

def _p_Chart1_Step2_sub9 : List BankStep := [
  .divGuard 1479 580 2,
  .divGuard 1480 581 0,
  .divGuard 1481 582 3,
  .divGuard 1482 583 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub9 = true := by decide +kernel

def _p_Chart1_Step2_sub10 : List BankStep := [
  .divGuard 1483 584 3,
  .divGuard 1484 585 2,
  .divGuard 1485 587 3,
  .divGuard 1486 588 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub10 = true := by decide +kernel

def _p_Chart1_Step2_sub11 : List BankStep := [
  .divGuard 1487 589 2,
  .divGuard 1488 590 1,
  .divGuard 1489 591 1,
  .divGuard 1490 592 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub11 = true := by decide +kernel

def _p_Chart1_Step2_sub12 : List BankStep := [
  .divGuard 1491 593 3,
  .divGuard 1492 594 1,
  .divGuard 1493 595 3,
  .divGuard 1494 596 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub12 = true := by decide +kernel

def _p_Chart1_Step2_sub13 : List BankStep := [
  .divGuard 1495 597 2,
  .divGuard 1496 598 0,
  .divGuard 1497 599 0,
  .divGuard 1498 600 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub13 = true := by decide +kernel

def _p_Chart1_Step2_sub14 : List BankStep := [
  .divGuard 1499 601 1,
  .divGuard 1500 602 1,
  .divGuard 1501 1500 2,
  .divGuard 1502 603 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub14 = true := by decide +kernel

def _p_Chart1_Step2_sub15 : List BankStep := [
  .divGuard 1503 1502 1,
  .divGuard 1504 604 2,
  .divGuard 1505 1504 3,
  .divGuard 1506 605 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub15 = true := by decide +kernel

def _p_Chart1_Step2_sub16 : List BankStep := [
  .divGuard 1507 1506 2,
  .divGuard 1508 606 2,
  .divGuard 1509 607 3,
  .divGuard 1510 608 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub16 = true := by decide +kernel

def _p_Chart1_Step2_sub17 : List BankStep := [
  .divGuard 1511 609 0,
  .divGuard 1512 1511 1,
  .divGuard 1513 610 2,
  .divGuard 1514 1513 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub17 = true := by decide +kernel

def _p_Chart1_Step2_sub18 : List BankStep := [
  .divGuard 1515 611 0,
  .divGuard 1516 612 1,
  .divGuard 1517 613 2,
  .divGuard 1518 614 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub18 = true := by decide +kernel

def _p_Chart1_Step2_sub19 : List BankStep := [
  .divGuard 1519 615 1,
  .divGuard 1520 616 1,
  .divGuard 1521 617 2,
  .divGuard 1522 618 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub19 = true := by decide +kernel

def _p_Chart1_Step2_sub20 : List BankStep := [
  .divGuard 1523 619 0,
  .divGuard 1524 620 3,
  .divGuard 1525 621 1,
  .divGuard 1526 622 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub20 = true := by decide +kernel

def _p_Chart1_Step2_sub21 : List BankStep := [
  .divGuard 1527 623 0,
  .divGuard 1528 624 1,
  .divGuard 1529 625 2,
  .divGuard 1530 626 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub21 = true := by decide +kernel

def _p_Chart1_Step2_sub22 : List BankStep := [
  .divGuard 1531 627 1,
  .divGuard 1532 628 2,
  .divGuard 1533 629 3,
  .divGuard 1534 630 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub22 = true := by decide +kernel

def _p_Chart1_Step2_sub23 : List BankStep := [
  .divGuard 1535 631 1,
  .divGuard 1536 632 3,
  .divGuard 1537 633 2,
  .divGuard 1538 634 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub23 = true := by decide +kernel

def _p_Chart1_Step2_sub24 : List BankStep := [
  .divGuard 1539 635 1,
  .divGuard 1540 636 2,
  .comb 1541 [(1232,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 2 1)])],
  .comb 1542 [(1235,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub24 = true := by decide +kernel

def _p_Chart1_Step2_sub25 : List BankStep := [
  .comb 1543 [(1236,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 1 2)])],
  .comb 1544 [(1237,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 0 2)])],
  .comb 1545 [(1240,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])],
  .comb 1546 [(1241,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub25 = true := by decide +kernel

def _p_Chart1_Step2_sub26 : List BankStep := [
  .comb 1547 [(1244,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 2 1)])],
  .divGuard 1548 1547 3,
  .comb 1549 [(1247,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 3 1)])],
  .comb 1550 [(974,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub26 = true := by decide +kernel

def _p_Chart1_Step2_sub27 : List BankStep := [
  .comb 1551 [(975,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1552 [(1268,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 3 2)])],
  .comb 1553 [(987,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1554 [(988,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub27 = true := by decide +kernel

def _p_Chart1_Step2_sub28 : List BankStep := [
  .comb 1555 [(385,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 2 3 1)])],
  .comb 1556 [(388,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 3 1)])],
  .comb 1557 [(991,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1558 [(992,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub28 = true := by decide +kernel

def _p_Chart1_Step2_sub29 : List BankStep := [
  .comb 1559 [(1293,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1560 [(1320,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 1 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 3)])],
  .comb 1561 [(1354,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 2 2 1 3 2),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 1 1 2 2 3 2),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 1 1 2 1 3 3)])],
  .comb 1562 [(1364,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub29 = true := by decide +kernel

def _p_Chart1_Step2_sub30 : List BankStep := [
  .comb 1563 [(1365,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 3 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 2 3 1)])],
  .comb 1564 [(801,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 3 2)])],
  .comb 1565 [(1372,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 0 1 2 2 3 2),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 0 1 2 1 3 3)])],
  .comb 1566 [(1376,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub30 = true := by decide +kernel

def _p_Chart1_Step2_sub31 : List BankStep := [
  .comb 1567 [(1377,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 2 2 3 1)])],
  .comb 1568 [(1381,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1569 [(819,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 2 2)])],
  .comb 1570 [(1385,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub31 = true := by decide +kernel

def _p_Chart1_Step2_sub32 : List BankStep := [
  .comb 1571 [(1386,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 3 1 1 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 2 2 1)])],
  .comb 1572 [(831,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 1 2)])],
  .comb 1573 [(1390,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1574 [(1403,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 3 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub32 = true := by decide +kernel

def _p_Chart1_Step2_sub33 : List BankStep := [
  .comb 1575 [(1417,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1576 [(867,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1577 [(869,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1578 [(871,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub33 = true := by decide +kernel

def _p_Chart1_Step2_sub34 : List BankStep := [
  .comb 1579 [(1473,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 3 3 1)])],
  .comb 1580 [(1474,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 1)])],
  .comb 1581 [(1475,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1)])],
  .comb 1582 [(1487,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub34 = true := by decide +kernel

def _p_Chart1_Step2_sub35 : List BankStep := [
  .comb 1583 [(1488,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 3 1)])],
  .comb 1584 [(1489,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])],
  .comb 1585 [(1490,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 1)])],
  .comb 1586 [(1495,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub35 = true := by decide +kernel

def _p_Chart1_Step2_sub36 : List BankStep := [
  .comb 1587 [(1496,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 3 1)])],
  .comb 1588 [(896,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 2 3 1)])],
  .comb 1589 [(1509,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 2 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 1)])],
  .comb 1590 [(1510,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub36 = true := by decide +kernel

def _p_Chart1_Step2_sub37 : List BankStep := [
  .comb 1591 [(1514,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1592 [(904,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 2 1)])],
  .comb 1593 [(1527,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 3 3 1)])],
  .comb 1594 [(1528,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub37 = true := by decide +kernel

def _p_Chart1_Step2_sub38 : List BankStep := [
  .comb 1595 [(905,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 1 1)])],
  .comb 1596 [(1529,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 3 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 2 3 1)])],
  .comb 1597 [(1538,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 3 1 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 1 2)])],
  .comb 1598 [(1539,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub38 = true := by decide +kernel

def _p_Chart1_Step2_sub39 : List BankStep := [
  .comb 1599 [(1540,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 3 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 2 2)])],
  .comb 1600 [(639,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 3 3 1)])],
  .comb 1601 [(640,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 2 1 3 1)])],
  .comb 1602 [(641,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub39 = true := by decide +kernel

def _p_Chart1_Step2_sub40 : List BankStep := [
  .comb 1603 [(1159,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0])],
  .comb 1604 [(1182,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 2)])],
  .comb 1605 [(1186,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 2)])],
  .comb 1606 [(1205,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub40 = true := by decide +kernel

def _p_Chart1_Step2_sub41 : List BankStep := [
  .comb 1607 [(1209,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(644,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0])],
  .comb 1608 [(1230,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 3 2)])],
  .comb 1609 [(1233,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1610 [(1234,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub41 = true := by decide +kernel

def _p_Chart1_Step2_sub42 : List BankStep := [
  .comb 1611 [(1238,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 2 1 3 1)])],
  .comb 1612 [(1239,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])],
  .comb 1613 [(1254,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])],
  .comb 1614 [(971,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub42 = true := by decide +kernel

def _p_Chart1_Step2_sub43 : List BankStep := [
  .comb 1615 [(972,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1616 [(1265,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 3 2)])],
  .comb 1617 [(978,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1618 [(979,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub43 = true := by decide +kernel

def _p_Chart1_Step2_sub44 : List BankStep := [
  .comb 1619 [(981,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1620 [(982,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1621 [(1272,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 2 2)])],
  .comb 1622 [(382,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub44 = true := by decide +kernel

def _p_Chart1_Step2_sub45 : List BankStep := [
  .comb 1623 [(1292,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1624 [(1312,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 2)])],
  .comb 1625 [(1318,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 1 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 3)])],
  .comb 1626 [(1357,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 1 2 2 2 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 1 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub45 = true := by decide +kernel

def _p_Chart1_Step2_sub46 : List BankStep := [
  .comb 1627 [(813,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 2 2)])],
  .comb 1628 [(1380,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1629 [(1387,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1630 [(1388,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 2 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub46 = true := by decide +kernel

def _p_Chart1_Step2_sub47 : List BankStep := [
  .comb 1631 [(1389,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 3 1 1 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 2 2 1)])],
  .comb 1632 [(1402,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 2 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 2 3 2)])],
  .comb 1633 [(1404,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 2 2 1 3 2)])],
  .comb 1634 [(1409,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub47 = true := by decide +kernel

def _p_Chart1_Step2_sub48 : List BankStep := [
  .comb 1635 [(1410,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 2 1 3 2)])],
  .comb 1636 [(1416,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1637 [(866,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1638 [(1470,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub48 = true := by decide +kernel

def _p_Chart1_Step2_sub49 : List BankStep := [
  .comb 1639 [(1471,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 2)])],
  .comb 1640 [(1472,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 3 1 1 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1)])],
  .comb 1641 [(873,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1642 [(875,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub49 = true := by decide +kernel

def _p_Chart1_Step2_sub50 : List BankStep := [
  .comb 1643 [(1480,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 2)])],
  .comb 1644 [(1482,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 2)])],
  .comb 1645 [(586,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 2 2 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 2 3 2)])],
  .comb 1646 [(1584,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub50 = true := by decide +kernel

def _p_Chart1_Step2_sub51 : List BankStep := [
  .comb 1647 [(1585,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 1)])],
  .comb 1648 [(1491,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 2)])],
  .comb 1649 [(1492,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 3 1)])],
  .comb 1650 [(1493,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub51 = true := by decide +kernel

def _p_Chart1_Step2_sub52 : List BankStep := [
  .comb 1651 [(893,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 2)])],
  .comb 1652 [(1494,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 3 1)])],
  .comb 1653 [(1505,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 3 2)])],
  .comb 1654 [(1507,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub52 = true := by decide +kernel

def _p_Chart1_Step2_sub53 : List BankStep := [
  .comb 1655 [(1508,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1656 [(902,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 2 1)])],
  .comb 1657 [(1534,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 2)])],
  .comb 1658 [(1535,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub53 = true := by decide +kernel

def _p_Chart1_Step2_sub54 : List BankStep := [
  .comb 1659 [(1536,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 2)])],
  .comb 1660 [(1597,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 3 1 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 1 2)])],
  .comb 1661 [(638,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 3 2)])],
  .comb 1662 [(1602,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub54 = true := by decide +kernel

def _p_Chart1_Step2_sub55 : List BankStep := [
  .comb 1663 [(642,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 3 2)])],
  .comb 1664 [(1106,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 2)])],
  .comb 1665 [(1117,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])],
  .comb 1666 [(1190,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub55 = true := by decide +kernel

def _p_Chart1_Step2_sub56 : List BankStep := [
  .comb 1667 [(1194,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0])],
  .comb 1668 [(1198,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(646,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0])],
  .comb 1669 [(1227,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1670 [(1228,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub56 = true := by decide +kernel

def _p_Chart1_Step2_sub57 : List BankStep := [
  .comb 1671 [(1229,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 0 2)])],
  .comb 1672 [(1245,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 3 1)])],
  .comb 1673 [(1246,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])],
  .comb 1674 [(964,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub57 = true := by decide +kernel

def _p_Chart1_Step2_sub58 : List BankStep := [
  .comb 1675 [(965,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1676 [(1253,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])],
  .comb 1677 [(966,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1678 [(968,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub58 = true := by decide +kernel

def _p_Chart1_Step2_sub59 : List BankStep := [
  .comb 1679 [(969,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1680 [(970,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1681 [(367,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 2)])],
  .comb 1682 [(1263,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub59 = true := by decide +kernel

def _p_Chart1_Step2_sub60 : List BankStep := [
  .comb 1683 [(1264,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 0 2)])],
  .comb 1684 [(1291,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1685 [(1307,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 2 3 2)])],
  .comb 1686 [(1308,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub60 = true := by decide +kernel

def _p_Chart1_Step2_sub61 : List BankStep := [
  .comb 1687 [(1309,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 1 3 2)])],
  .comb 1688 [(1310,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 1 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 2 1)])],
  .comb 1689 [(1311,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 2)])],
  .comb 1690 [(1351,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub61 = true := by decide +kernel

def _p_Chart1_Step2_sub62 : List BankStep := [
  .comb 1691 [(1353,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 2 3 2)])],
  .comb 1692 [(1373,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1693 [(1375,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 2 2 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1694 [(1378,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub62 = true := by decide +kernel

def _p_Chart1_Step2_sub63 : List BankStep := [
  .comb 1695 [(1379,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 2 2 1),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 0 1 1 3 2 1),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 0 1 1 2 2 2)])],
  .comb 1696 [(1411,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1697 [(1412,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 3 2)])],
  .comb 1698 [(1413,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub63 = true := by decide +kernel

def _p_Chart1_Step2_sub64 : List BankStep := [
  .comb 1699 [(1414,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 2 2)])],
  .comb 1700 [(1415,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 2 2)])],
  .comb 1701 [(1463,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 3)])],
  .comb 1702 [(1466,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub64 = true := by decide +kernel

def _p_Chart1_Step2_sub65 : List BankStep := [
  .comb 1703 [(1467,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 2)])],
  .comb 1704 [(868,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1705 [(872,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1706 [(877,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub65 = true := by decide +kernel

def _p_Chart1_Step2_sub66 : List BankStep := [
  .comb 1707 [(1484,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 1)])],
  .comb 1708 [(1485,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 2)])],
  .comb 1709 [(1486,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 2 3 1)])],
  .comb 1710 [(892,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub66 = true := by decide +kernel

def _p_Chart1_Step2_sub67 : List BankStep := [
  .comb 1711 [(1650,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 2)])],
  .comb 1712 [(1652,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 3 1)])],
  .comb 1713 [(1586,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 2)])],
  .comb 1714 [(1587,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub67 = true := by decide +kernel

def _p_Chart1_Step2_sub68 : List BankStep := [
  .comb 1715 [(1499,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 2 3 2)])],
  .comb 1716 [(1501,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 2 2 3 1)])],
  .comb 1717 [(1503,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1718 [(1530,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub68 = true := by decide +kernel

def _p_Chart1_Step2_sub69 : List BankStep := [
  .comb 1719 [(1532,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 3)])],
  .comb 1720 [(1533,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 2 3 2)])],
  .comb 1721 [(1537,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 3)])],
  .comb 1722 [(637,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub69 = true := by decide +kernel

def _p_Chart1_Step2_sub70 : List BankStep := [
  .comb 1723 [(1601,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 2)])],
  .comb 1724 [(1663,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 3 2)])],
  .comb 1725 [(1148,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 2)])],
  .comb 1726 [(1151,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub70 = true := by decide +kernel

def _p_Chart1_Step2_sub71 : List BankStep := [
  .comb 1727 [(1155,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(648,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0])],
  .comb 1728 [(1223,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1729 [(1224,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 2 2)])],
  .comb 1730 [(1226,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub71 = true := by decide +kernel

def _p_Chart1_Step2_sub72 : List BankStep := [
  .comb 1731 [(956,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1732 [(957,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1733 [(959,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1734 [(960,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub72 = true := by decide +kernel

def _p_Chart1_Step2_sub73 : List BankStep := [
  .comb 1735 [(961,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1736 [(962,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1737 [(1250,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 1 1)])],
  .divGuard 1738 1737 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub73 = true := by decide +kernel

def _p_Chart1_Step2_sub74 : List BankStep := [
  .comb 1739 [(1251,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 1 3 1)])],
  .comb 1740 [(1252,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 3 1)])],
  .comb 1741 [(1255,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])],
  .comb 1742 [(362,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub74 = true := by decide +kernel

def _p_Chart1_Step2_sub75 : List BankStep := [
  .comb 1743 [(364,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 2)])],
  .comb 1744 [(1261,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 0 2)])],
  .comb 1745 [(1290,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1746 [(1303,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub75 = true := by decide +kernel

def _p_Chart1_Step2_sub76 : List BankStep := [
  .comb 1747 [(1304,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 2)])],
  .comb 1748 [(1305,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 3 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 2 2)])],
  .comb 1749 [(1329,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 2)])],
  .comb 1750 [(780,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub76 = true := by decide +kernel

def _p_Chart1_Step2_sub77 : List BankStep := [
  .comb 1751 [(783,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 1 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1752 [(786,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 0 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1753 [(1355,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1754 [(1358,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub77 = true := by decide +kernel

def _p_Chart1_Step2_sub78 : List BankStep := [
  .comb 1755 [(1359,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1756 [(1360,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 2 3 2)])],
  .comb 1757 [(1361,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 0 3 1 1 3 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 0 2 1 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1758 [(1362,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub78 = true := by decide +kernel

def _p_Chart1_Step2_sub79 : List BankStep := [
  .comb 1759 [(1363,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2)])],
  .comb 1760 [(1366,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1761 [(1367,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 0 3 1 1 2 1),_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 0 2 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 2 2)])],
  .comb 1762 [(1368,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub79 = true := by decide +kernel

def _p_Chart1_Step2_sub80 : List BankStep := [
  .comb 1763 [(1369,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 3 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 2 2)])],
  .comb 1764 [(1405,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1765 [(1406,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 2 3 2)])],
  .comb 1766 [(1407,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 1 (_p_Chart1_Step2_m3 0 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub80 = true := by decide +kernel

def _p_Chart1_Step2_sub81 : List BankStep := [
  .comb 1767 [(1408,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 2 (_p_Chart1_Step2_m3 0 2 1 2 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 1 2 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 3 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 2 2)])],
  .comb 1768 [(1462,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 3)])],
  .comb 1769 [(1465,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 3 3 1)])],
  .comb 1770 [(1469,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub81 = true := by decide +kernel

def _p_Chart1_Step2_sub82 : List BankStep := [
  .comb 1771 [(870,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1772 [(874,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1773 [(876,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1774 [(884,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub82 = true := by decide +kernel

def _p_Chart1_Step2_sub83 : List BankStep := [
  .comb 1775 [(887,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 2)])],
  .comb 1776 [(888,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 2)])],
  .comb 1777 [(1645,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 3 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 2 2 1 3 2)])],
  .comb 1778 [(1708,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub83 = true := by decide +kernel

def _p_Chart1_Step2_sub84 : List BankStep := [
  .comb 1779 [(1709,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 2 3 1)])],
  .comb 1780 [(1582,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 2)])],
  .comb 1781 [(1583,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])],
  .comb 1782 [(1648,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub84 = true := by decide +kernel

def _p_Chart1_Step2_sub85 : List BankStep := [
  .comb 1783 [(1649,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 3 1)])],
  .comb 1784 [(1497,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 2 2 1 3 2)])],
  .comb 1785 [(1498,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 2 3 1)])],
  .comb 1786 [(1512,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub85 = true := by decide +kernel

def _p_Chart1_Step2_sub86 : List BankStep := [
  .comb 1787 [(1520,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 2 3 3)])],
  .comb 1788 [(1522,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 1 3 3)])],
  .comb 1789 [(1524,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 2 2 2 3 2)])],
  .comb 1790 [(1721,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 2 3 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub86 = true := by decide +kernel

def _p_Chart1_Step2_sub87 : List BankStep := [
  .comb 1791 [(1598,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 2 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 3)])],
  .comb 1792 [(1599,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 3),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 2 1)])],
  .comb 1793 [(1722,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 2 1 3 3)])],
  .comb 1794 [(1661,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub87 = true := by decide +kernel

def _p_Chart1_Step2_sub88 : List BankStep := [
  .comb 1795 [(1600,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 3)])],
  .comb 1796 [(1113,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1797 [(1125,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0])],
  .comb 1798 [(1129,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub88 = true := by decide +kernel

def _p_Chart1_Step2_sub89 : List BankStep := [
  .comb 1799 [(1133,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0]),(650,[_p_Chart1_Step2_tP 1 _p_Chart1_Step2_m0])],
  .comb 1800 [(1728,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 3 2)])],
  .comb 1801 [(947,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])],
  .comb 1802 [(1544,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub89 = true := by decide +kernel

def _p_Chart1_Step2_sub90 : List BankStep := [
  .comb 1803 [(1731,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])],
  .comb 1804 [(973,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 3 1)])],
  .comb 1805 [(368,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 3 2)])],
  .comb 1806 [(1267,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub90 = true := by decide +kernel

def _p_Chart1_Step2_sub91 : List BankStep := [
  .comb 1807 [(389,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 2 3 1)])],
  .comb 1808 [(1557,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1)])],
  .comb 1809 [(993,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 1)])],
  .comb 1810 [(994,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub91 = true := by decide +kernel

def _p_Chart1_Step2_sub92 : List BankStep := [
  .comb 1811 [(995,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1812 [(1287,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 1 3 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 2 3 2)])],
  .comb 1813 [(1313,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 2)])],
  .comb 1814 [(1315,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub92 = true := by decide +kernel

def _p_Chart1_Step2_sub93 : List BankStep := [
  .comb 1815 [(1322,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1816 [(1323,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 2 1 2),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 3)])],
  .comb 1817 [(1015,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 2 1 3 1)])],
  .comb 1818 [(1018,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub93 = true := by decide +kernel

def _p_Chart1_Step2_sub94 : List BankStep := [
  .comb 1819 [(1636,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 3 1)])],
  .comb 1820 [(1423,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 2 1 2 3 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m4 0 2 1 1 2 1 3 1)])],
  .comb 1821 [(889,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 2 1 3 1)])],
  .comb 1822 [(1779,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub94 = true := by decide +kernel

def _p_Chart1_Step2_sub95 : List BankStep := [
  .comb 1823 [(1713,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 1 1)])],
  .comb 1824 [(895,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 3 1)])],
  .comb 1825 [(906,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m1 0 1)])],
  .comb 1826 [(1799,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 2 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 1 1 2 2),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub95 = true := by decide +kernel

def _p_Chart1_Step2_sub96 : List BankStep := [
  .comb 1827 [(1607,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(660,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 0 1 1 1 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 2 1),_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 2 2)])],
  .comb 1828 [(1670,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 2 2)])],
  .comb 1829 [(1609,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m2 0 1 1 2)])],
  .comb 1830 [(949,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub96 = true := by decide +kernel

def _p_Chart1_Step2_sub97 : List BankStep := [
  .comb 1831 [(958,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m3 1 1 2 1 3 1)])],
  .comb 1832 [(1677,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 1 3 1)])],
  .comb 1833 [(1260,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 2 1)])],
  .comb 1834 [(1617,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub97 = true := by decide +kernel

def _p_Chart1_Step2_sub98 : List BankStep := [
  .comb 1835 [(1269,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m1 3 2)])],
  .comb 1836 [(984,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 1 3 1)])],
  .comb 1837 [(386,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 1 2 3 1)])],
  .comb 1838 [(1809,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub98 = true := by decide +kernel

def _p_Chart1_Step2_sub99 : List BankStep := [
  .comb 1839 [(1279,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 2 2 2 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 1 1 2 3 3 1)])],
  .comb 1840 [(1316,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tP 1 (_p_Chart1_Step2_m2 0 1 2 1)])],
  .comb 1841 [(1331,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 2 2 3 1)])],
  .comb 1842 [(1332,[_p_Chart1_Step2_tN 0 _p_Chart1_Step2_m0]),(652,[_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 2 1 1 2 1),_p_Chart1_Step2_tN 0 (_p_Chart1_Step2_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step2_sub99 = true := by decide +kernel

def stepChunk2 : List BankStep := _p_Chart1_Step2_sub0 ++ _p_Chart1_Step2_sub1 ++ _p_Chart1_Step2_sub2 ++ _p_Chart1_Step2_sub3 ++ _p_Chart1_Step2_sub4 ++ _p_Chart1_Step2_sub5 ++ _p_Chart1_Step2_sub6 ++ _p_Chart1_Step2_sub7 ++ _p_Chart1_Step2_sub8 ++ _p_Chart1_Step2_sub9 ++ _p_Chart1_Step2_sub10 ++ _p_Chart1_Step2_sub11 ++ _p_Chart1_Step2_sub12 ++ _p_Chart1_Step2_sub13 ++ _p_Chart1_Step2_sub14 ++ _p_Chart1_Step2_sub15 ++ _p_Chart1_Step2_sub16 ++ _p_Chart1_Step2_sub17 ++ _p_Chart1_Step2_sub18 ++ _p_Chart1_Step2_sub19 ++ _p_Chart1_Step2_sub20 ++ _p_Chart1_Step2_sub21 ++ _p_Chart1_Step2_sub22 ++ _p_Chart1_Step2_sub23 ++ _p_Chart1_Step2_sub24 ++ _p_Chart1_Step2_sub25 ++ _p_Chart1_Step2_sub26 ++ _p_Chart1_Step2_sub27 ++ _p_Chart1_Step2_sub28 ++ _p_Chart1_Step2_sub29 ++ _p_Chart1_Step2_sub30 ++ _p_Chart1_Step2_sub31 ++ _p_Chart1_Step2_sub32 ++ _p_Chart1_Step2_sub33 ++ _p_Chart1_Step2_sub34 ++ _p_Chart1_Step2_sub35 ++ _p_Chart1_Step2_sub36 ++ _p_Chart1_Step2_sub37 ++ _p_Chart1_Step2_sub38 ++ _p_Chart1_Step2_sub39 ++ _p_Chart1_Step2_sub40 ++ _p_Chart1_Step2_sub41 ++ _p_Chart1_Step2_sub42 ++ _p_Chart1_Step2_sub43 ++ _p_Chart1_Step2_sub44 ++ _p_Chart1_Step2_sub45 ++ _p_Chart1_Step2_sub46 ++ _p_Chart1_Step2_sub47 ++ _p_Chart1_Step2_sub48 ++ _p_Chart1_Step2_sub49 ++ _p_Chart1_Step2_sub50 ++ _p_Chart1_Step2_sub51 ++ _p_Chart1_Step2_sub52 ++ _p_Chart1_Step2_sub53 ++ _p_Chart1_Step2_sub54 ++ _p_Chart1_Step2_sub55 ++ _p_Chart1_Step2_sub56 ++ _p_Chart1_Step2_sub57 ++ _p_Chart1_Step2_sub58 ++ _p_Chart1_Step2_sub59 ++ _p_Chart1_Step2_sub60 ++ _p_Chart1_Step2_sub61 ++ _p_Chart1_Step2_sub62 ++ _p_Chart1_Step2_sub63 ++ _p_Chart1_Step2_sub64 ++ _p_Chart1_Step2_sub65 ++ _p_Chart1_Step2_sub66 ++ _p_Chart1_Step2_sub67 ++ _p_Chart1_Step2_sub68 ++ _p_Chart1_Step2_sub69 ++ _p_Chart1_Step2_sub70 ++ _p_Chart1_Step2_sub71 ++ _p_Chart1_Step2_sub72 ++ _p_Chart1_Step2_sub73 ++ _p_Chart1_Step2_sub74 ++ _p_Chart1_Step2_sub75 ++ _p_Chart1_Step2_sub76 ++ _p_Chart1_Step2_sub77 ++ _p_Chart1_Step2_sub78 ++ _p_Chart1_Step2_sub79 ++ _p_Chart1_Step2_sub80 ++ _p_Chart1_Step2_sub81 ++ _p_Chart1_Step2_sub82 ++ _p_Chart1_Step2_sub83 ++ _p_Chart1_Step2_sub84 ++ _p_Chart1_Step2_sub85 ++ _p_Chart1_Step2_sub86 ++ _p_Chart1_Step2_sub87 ++ _p_Chart1_Step2_sub88 ++ _p_Chart1_Step2_sub89 ++ _p_Chart1_Step2_sub90 ++ _p_Chart1_Step2_sub91 ++ _p_Chart1_Step2_sub92 ++ _p_Chart1_Step2_sub93 ++ _p_Chart1_Step2_sub94 ++ _p_Chart1_Step2_sub95 ++ _p_Chart1_Step2_sub96 ++ _p_Chart1_Step2_sub97 ++ _p_Chart1_Step2_sub98 ++ _p_Chart1_Step2_sub99

theorem step2_ok : checkStepChunk bank (deg3Guards 1) stepChunk2 = true := by
  unfold stepChunk2 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
