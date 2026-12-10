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
  .divGuard 1443 1442 1,
  .divGuard 1444 1443 2,
  .divGuard 1445 1444 2,
  .divGuard 1446 1445 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .divGuard 1447 552 0,
  .divGuard 1448 1447 1,
  .divGuard 1449 1448 2,
  .divGuard 1450 1449 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .divGuard 1451 1450 3,
  .divGuard 1452 553 0,
  .divGuard 1453 554 0,
  .divGuard 1454 555 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 1455 556 1,
  .divGuard 1456 557 3,
  .divGuard 1457 558 0,
  .divGuard 1458 559 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 1459 560 1,
  .divGuard 1460 561 1,
  .divGuard 1461 562 2,
  .divGuard 1462 563 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .divGuard 1463 564 2,
  .divGuard 1464 565 3,
  .divGuard 1465 566 1,
  .divGuard 1466 567 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .divGuard 1467 568 0,
  .divGuard 1468 569 2,
  .divGuard 1469 570 2,
  .divGuard 1470 571 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .divGuard 1471 572 1,
  .divGuard 1472 573 1,
  .divGuard 1473 574 1,
  .divGuard 1474 575 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .divGuard 1475 576 1,
  .divGuard 1476 577 0,
  .divGuard 1477 578 0,
  .divGuard 1478 579 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .divGuard 1479 580 2,
  .divGuard 1480 581 0,
  .divGuard 1481 582 3,
  .divGuard 1482 583 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .divGuard 1483 584 3,
  .divGuard 1484 585 2,
  .divGuard 1485 587 3,
  .divGuard 1486 588 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .divGuard 1487 589 2,
  .divGuard 1488 590 1,
  .divGuard 1489 591 1,
  .divGuard 1490 592 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .divGuard 1491 593 3,
  .divGuard 1492 594 1,
  .divGuard 1493 595 3,
  .divGuard 1494 596 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .divGuard 1495 597 2,
  .divGuard 1496 598 0,
  .divGuard 1497 599 0,
  .divGuard 1498 600 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .divGuard 1499 601 1,
  .divGuard 1500 602 1,
  .divGuard 1501 1500 2,
  .divGuard 1502 603 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .divGuard 1503 1502 1,
  .divGuard 1504 604 2,
  .divGuard 1505 1504 3,
  .divGuard 1506 605 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .divGuard 1507 1506 2,
  .divGuard 1508 606 2,
  .divGuard 1509 607 3,
  .divGuard 1510 608 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .divGuard 1511 609 0,
  .divGuard 1512 1511 1,
  .divGuard 1513 610 2,
  .divGuard 1514 1513 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .divGuard 1515 611 0,
  .divGuard 1516 612 1,
  .divGuard 1517 613 2,
  .divGuard 1518 614 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .divGuard 1519 615 1,
  .divGuard 1520 616 1,
  .divGuard 1521 617 2,
  .divGuard 1522 618 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .divGuard 1523 619 0,
  .divGuard 1524 620 3,
  .divGuard 1525 621 1,
  .divGuard 1526 622 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .divGuard 1527 623 0,
  .divGuard 1528 624 1,
  .divGuard 1529 625 2,
  .divGuard 1530 626 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .divGuard 1531 627 1,
  .divGuard 1532 628 2,
  .divGuard 1533 629 3,
  .divGuard 1534 630 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .divGuard 1535 631 1,
  .divGuard 1536 632 3,
  .divGuard 1537 633 2,
  .divGuard 1538 634 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .divGuard 1539 635 1,
  .divGuard 1540 636 2,
  .comb 1541 [(1232,[tP 1 m0]),(644,[tP 1 (m1 2 1)])],
  .comb 1542 [(1235,[tP 1 m0]),(644,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 1543 [(1236,[tP 1 m0]),(644,[tP 1 (m1 1 2)])],
  .comb 1544 [(1237,[tP 1 m0]),(644,[tP 1 (m1 0 2)])],
  .comb 1545 [(1240,[tP 1 m0]),(644,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1546 [(1241,[tP 1 m0]),(644,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 1547 [(1244,[tP 1 m0]),(644,[tN 0 (m1 2 1)])],
  .divGuard 1548 1547 3,
  .comb 1549 [(1247,[tP 1 m0]),(644,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1550 [(974,[tP 1 m0]),(644,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 1551 [(975,[tP 1 m0]),(644,[tP 1 (m2 0 1 3 1)])],
  .comb 1552 [(1268,[tP 1 m0]),(644,[tP 1 (m1 3 2)])],
  .comb 1553 [(987,[tP 1 m0]),(644,[tP 1 (m2 1 1 2 1)])],
  .comb 1554 [(988,[tP 1 m0]),(644,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 1555 [(385,[tP 1 m0]),(644,[tP 1 (m2 2 2 3 1)])],
  .comb 1556 [(388,[tP 1 m0]),(644,[tN 0 (m2 0 2 3 1)])],
  .comb 1557 [(991,[tP 1 m0]),(644,[tP 1 (m2 0 1 2 1)])],
  .comb 1558 [(992,[tP 1 m0]),(644,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 1559 [(1293,[tP 1 m0]),(644,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1560 [(1320,[tP 1 m0]),(644,[tP 1 (m2 0 2 1 2),tP 1 (m2 0 1 1 3)])],
  .comb 1561 [(1354,[tP 1 m0]),(644,[tP 1 (m3 1 2 2 1 3 2),tP 2 (m3 1 1 2 2 3 2),tP 2 (m3 1 1 2 1 3 3)])],
  .comb 1562 [(1364,[tP 1 m0]),(644,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 1563 [(1365,[tP 1 m0]),(644,[tN 0 (m3 1 3 2 1 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 1564 [(801,[tP 1 m0]),(644,[tN 0 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 1565 [(1372,[tP 1 m0]),(644,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 2 (m3 0 1 2 2 3 2),tP 2 (m3 0 1 2 1 3 3)])],
  .comb 1566 [(1376,[tP 1 m0]),(644,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 1567 [(1377,[tP 1 m0]),(644,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 1568 [(1381,[tP 1 m0]),(644,[tN 0 (m2 1 1 2 1)])],
  .comb 1569 [(819,[tP 1 m0]),(644,[tP 1 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 1570 [(1385,[tP 1 m0]),(644,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 1571 [(1386,[tP 1 m0]),(644,[tP 1 (m3 0 3 1 1 2 1),tP 1 (m3 0 2 1 2 2 1)])],
  .comb 1572 [(831,[tP 1 m0]),(644,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])],
  .comb 1573 [(1390,[tP 1 m0]),(644,[tP 1 (m2 0 1 1 1)])],
  .comb 1574 [(1403,[tP 1 m0]),(644,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 3 3 1),tN 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 1575 [(1417,[tP 1 m0]),(644,[tN 0 (m2 0 1 2 1)])],
  .comb 1576 [(867,[tP 1 m0]),(644,[tP 1 (m2 2 1 3 1)])],
  .comb 1577 [(869,[tP 1 m0]),(644,[tP 1 (m2 1 1 3 1)])],
  .comb 1578 [(871,[tP 1 m0]),(644,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 1579 [(1473,[tP 1 m0]),(644,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 1580 [(1474,[tP 1 m0]),(644,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 1581 [(1475,[tP 1 m0]),(644,[tN 0 (m4 0 3 1 1 2 1 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 1582 [(1487,[tP 1 m0]),(644,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 1583 [(1488,[tP 1 m0]),(644,[tN 0 (m2 1 2 3 1)])],
  .comb 1584 [(1489,[tP 1 m0]),(644,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1585 [(1490,[tP 1 m0]),(644,[tN 0 (m2 0 2 2 1)])],
  .comb 1586 [(1495,[tP 1 m0]),(644,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 1587 [(1496,[tP 1 m0]),(644,[tN 0 (m2 0 2 3 1)])],
  .comb 1588 [(896,[tP 1 m0]),(644,[tP 1 (m2 2 2 3 1)])],
  .comb 1589 [(1509,[tP 1 m0]),(644,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1590 [(1510,[tP 1 m0]),(644,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 1591 [(1514,[tP 1 m0]),(644,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1592 [(904,[tP 1 m0]),(644,[tP 1 (m2 1 2 2 1)])],
  .comb 1593 [(1527,[tP 1 m0]),(644,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 2 2 3 3 1)])],
  .comb 1594 [(1528,[tP 1 m0]),(644,[tN 0 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 1595 [(905,[tP 1 m0]),(644,[tP 1 (m2 0 2 1 1)])],
  .comb 1596 [(1529,[tP 1 m0]),(644,[tP 1 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 1597 [(1538,[tP 1 m0]),(644,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])],
  .comb 1598 [(1539,[tP 1 m0]),(644,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 1599 [(1540,[tP 1 m0]),(644,[tN 0 (m2 1 3 2 1),tN 0 (m2 1 2 2 2)])],
  .comb 1600 [(639,[tP 1 m0]),(644,[tP 1 (m2 2 3 3 1)])],
  .comb 1601 [(640,[tP 1 m0]),(644,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 1602 [(641,[tP 1 m0]),(644,[tN 0 (m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 1603 [(1159,[tP 1 m0]),(644,[tN 0 m0])],
  .comb 1604 [(1182,[tP 1 m0]),(644,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2)])],
  .comb 1605 [(1186,[tP 1 m0]),(644,[tP 1 (m2 0 2 2 1),tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2)])],
  .comb 1606 [(1205,[tP 1 m0]),(644,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 1607 [(1209,[tP 1 m0]),(644,[tN 0 m0])],
  .comb 1608 [(1230,[tN 0 m0]),(646,[tN 0 (m1 3 2)])],
  .comb 1609 [(1233,[tN 0 m0]),(646,[tN 0 (m2 1 1 2 1)])],
  .comb 1610 [(1234,[tN 0 m0]),(646,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 1611 [(1238,[tN 0 m0]),(646,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1612 [(1239,[tN 0 m0]),(646,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1613 [(1254,[tN 0 m0]),(646,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1614 [(971,[tN 0 m0]),(646,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 1615 [(972,[tN 0 m0]),(646,[tP 1 (m2 0 1 3 1)])],
  .comb 1616 [(1265,[tN 0 m0]),(646,[tN 0 (m1 3 2)])],
  .comb 1617 [(978,[tN 0 m0]),(646,[tP 1 (m2 1 1 3 1)])],
  .comb 1618 [(979,[tN 0 m0]),(646,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 1619 [(981,[tN 0 m0]),(646,[tN 0 (m2 0 1 2 1)])],
  .comb 1620 [(982,[tN 0 m0]),(646,[tN 0 (m2 0 1 1 1)])],
  .comb 1621 [(1272,[tN 0 m0]),(646,[tP 1 (m1 2 2)])],
  .comb 1622 [(382,[tN 0 m0]),(646,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 1623 [(1292,[tN 0 m0]),(646,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1624 [(1312,[tN 0 m0]),(646,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 1625 [(1318,[tN 0 m0]),(646,[tP 1 (m2 0 2 1 2),tP 1 (m2 0 1 1 3)])],
  .comb 1626 [(1357,[tN 0 m0]),(646,[tN 1 (m3 1 2 2 2 3 1),tN 1 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 1627 [(813,[tN 0 m0]),(646,[tN 0 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 1628 [(1380,[tN 0 m0]),(646,[tP 1 (m2 1 1 3 1)])],
  .comb 1629 [(1387,[tN 0 m0]),(646,[tN 0 (m2 0 1 1 1)])],
  .comb 1630 [(1388,[tN 0 m0]),(646,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 1631 [(1389,[tN 0 m0]),(646,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1)])],
  .comb 1632 [(1402,[tN 0 m0]),(646,[tP 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 1633 [(1404,[tN 0 m0]),(646,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 1634 [(1409,[tN 0 m0]),(646,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 1635 [(1410,[tN 0 m0]),(646,[tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2)])],
  .comb 1636 [(1416,[tN 0 m0]),(646,[tP 1 (m2 0 1 3 1)])],
  .comb 1637 [(866,[tN 0 m0]),(646,[tN 0 (m2 2 1 3 1)])],
  .comb 1638 [(1470,[tN 0 m0]),(646,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 1639 [(1471,[tN 0 m0]),(646,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 1 (m4 0 1 1 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 1640 [(1472,[tN 0 m0]),(646,[tN 0 (m4 0 3 1 1 2 1 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 1641 [(873,[tN 0 m0]),(646,[tP 1 (m2 1 1 2 1)])],
  .comb 1642 [(875,[tN 0 m0]),(646,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 1643 [(1480,[tN 0 m0]),(646,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 1644 [(1482,[tN 0 m0]),(646,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 1),tP 2 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 1645 [(586,[tN 0 m0]),(646,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 2),tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 1646 [(1584,[tN 0 m0]),(646,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 1647 [(1585,[tN 0 m0]),(646,[tN 0 (m2 0 2 2 1)])],
  .comb 1648 [(1491,[tN 0 m0]),(646,[tP 1 (m2 1 1 3 2)])],
  .comb 1649 [(1492,[tN 0 m0]),(646,[tN 0 (m2 1 2 3 1)])],
  .comb 1650 [(1493,[tN 0 m0]),(646,[tP 1 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 1651 [(893,[tN 0 m0]),(646,[tP 1 (m2 2 1 3 2)])],
  .comb 1652 [(1494,[tN 0 m0]),(646,[tN 0 (m2 0 2 3 1)])],
  .comb 1653 [(1505,[tN 0 m0]),(646,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 1654 [(1507,[tN 0 m0]),(646,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 1655 [(1508,[tN 0 m0]),(646,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1656 [(902,[tN 0 m0]),(646,[tN 0 (m2 1 2 2 1)])],
  .comb 1657 [(1534,[tN 0 m0]),(646,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 1658 [(1535,[tN 0 m0]),(646,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 1659 [(1536,[tN 0 m0]),(646,[tN 0 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2)])],
  .comb 1660 [(1597,[tN 0 m0]),(646,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])],
  .comb 1661 [(638,[tN 0 m0]),(646,[tP 1 (m2 1 2 3 2)])],
  .comb 1662 [(1602,[tN 0 m0]),(646,[tN 0 (m2 0 3 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 1663 [(642,[tN 0 m0]),(646,[tP 1 (m2 0 2 3 2)])],
  .comb 1664 [(1106,[tN 0 m0]),(646,[tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 2 2 3 1),tP 1 (m2 2 1 3 2)])],
  .comb 1665 [(1117,[tN 0 m0]),(646,[tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1666 [(1190,[tN 0 m0]),(646,[tN 0 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 1667 [(1194,[tN 0 m0]),(646,[tP 1 m0])],
  .comb 1668 [(1198,[tN 0 m0]),(646,[tN 0 m0])],
  .comb 1669 [(1227,[tN 0 m0]),(648,[tP 1 (m2 2 1 3 1)])],
  .comb 1670 [(1228,[tN 0 m0]),(648,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 1671 [(1229,[tN 0 m0]),(648,[tP 1 (m1 0 2)])],
  .comb 1672 [(1245,[tN 0 m0]),(648,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1673 [(1246,[tN 0 m0]),(648,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1674 [(964,[tN 0 m0]),(648,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 1675 [(965,[tN 0 m0]),(648,[tN 0 (m2 0 1 3 1)])],
  .comb 1676 [(1253,[tN 0 m0]),(648,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1677 [(966,[tN 0 m0]),(648,[tP 1 (m2 1 1 3 1)])],
  .comb 1678 [(968,[tN 0 m0]),(648,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 1679 [(969,[tN 0 m0]),(648,[tP 1 (m2 0 1 2 1)])],
  .comb 1680 [(970,[tN 0 m0]),(648,[tN 0 (m2 0 1 2 1)])],
  .comb 1681 [(367,[tN 0 m0]),(648,[tN 0 (m2 2 1 3 2)])],
  .comb 1682 [(1263,[tN 0 m0]),(648,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 1683 [(1264,[tN 0 m0]),(648,[tP 1 (m1 0 2)])],
  .comb 1684 [(1291,[tN 0 m0]),(648,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1685 [(1307,[tN 0 m0]),(648,[tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])],
  .comb 1686 [(1308,[tN 0 m0]),(648,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 1687 [(1309,[tN 0 m0]),(648,[tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])],
  .comb 1688 [(1310,[tN 0 m0]),(648,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 1689 [(1311,[tN 0 m0]),(648,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 1690 [(1351,[tN 0 m0]),(648,[tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 1691 [(1353,[tN 0 m0]),(648,[tN 0 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 1692 [(1373,[tN 0 m0]),(648,[tP 1 (m2 2 1 3 1)])],
  .comb 1693 [(1375,[tN 0 m0]),(648,[tN 0 (m3 0 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 2 3 1),tN 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1694 [(1378,[tN 0 m0]),(648,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 1695 [(1379,[tN 0 m0]),(648,[tP 1 (m3 0 2 1 2 2 1),tP 2 (m3 0 1 1 3 2 1),tP 2 (m3 0 1 1 2 2 2)])],
  .comb 1696 [(1411,[tN 0 m0]),(648,[tP 1 (m2 0 1 3 1)])],
  .comb 1697 [(1412,[tN 0 m0]),(648,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 1698 [(1413,[tN 0 m0]),(648,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 1699 [(1414,[tN 0 m0]),(648,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m3 0 1 1 2 2 2)])],
  .comb 1700 [(1415,[tN 0 m0]),(648,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 1701 [(1463,[tN 0 m0]),(648,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 1702 [(1466,[tN 0 m0]),(648,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 1703 [(1467,[tN 0 m0]),(648,[tP 2 (m4 0 2 1 2 2 1 3 1),tP 2 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 1704 [(868,[tN 0 m0]),(648,[tN 0 (m2 1 1 3 1)])],
  .comb 1705 [(872,[tN 0 m0]),(648,[tP 1 (m2 1 1 2 1)])],
  .comb 1706 [(877,[tN 0 m0]),(648,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 1707 [(1484,[tN 0 m0]),(648,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 1708 [(1485,[tN 0 m0]),(648,[tP 1 (m2 1 1 3 2)])],
  .comb 1709 [(1486,[tN 0 m0]),(648,[tP 1 (m2 2 2 3 1)])],
  .comb 1710 [(892,[tN 0 m0]),(648,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 1711 [(1650,[tN 0 m0]),(648,[tN 0 (m2 0 1 3 2)])],
  .comb 1712 [(1652,[tN 0 m0]),(648,[tP 1 (m2 0 2 3 1)])],
  .comb 1713 [(1586,[tN 0 m0]),(648,[tP 1 (m2 0 1 2 2)])],
  .comb 1714 [(1587,[tN 0 m0]),(648,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 1715 [(1499,[tN 0 m0]),(648,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 2 2 3 2)])],
  .comb 1716 [(1501,[tN 0 m0]),(648,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 1717 [(1503,[tN 0 m0]),(648,[tP 1 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1718 [(1530,[tN 0 m0]),(648,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 1719 [(1532,[tN 0 m0]),(648,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 1720 [(1533,[tN 0 m0]),(648,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 1721 [(1537,[tN 0 m0]),(648,[tP 1 (m2 2 2 3 2),tP 1 (m2 2 1 3 3)])],
  .comb 1722 [(637,[tN 0 m0]),(648,[tP 1 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 1723 [(1601,[tN 0 m0]),(648,[tN 0 (m2 0 2 2 2)])],
  .comb 1724 [(1663,[tN 0 m0]),(648,[tN 0 (m2 0 2 3 2)])],
  .comb 1725 [(1148,[tN 0 m0]),(648,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 1726 [(1151,[tN 0 m0]),(648,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 1727 [(1155,[tN 0 m0]),(648,[tN 0 m0])],
  .comb 1728 [(1223,[tP 1 m0]),(650,[tP 1 (m2 2 1 3 1)])],
  .comb 1729 [(1224,[tP 1 m0]),(650,[tN 0 (m1 2 2)])],
  .comb 1730 [(1226,[tP 1 m0]),(650,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 1731 [(956,[tP 1 m0]),(650,[tN 0 (m2 2 1 3 1)])],
  .comb 1732 [(957,[tP 1 m0]),(650,[tN 0 (m2 1 1 3 1)])],
  .comb 1733 [(959,[tP 1 m0]),(650,[tP 1 (m2 1 1 3 1)])],
  .comb 1734 [(960,[tP 1 m0]),(650,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 1735 [(961,[tP 1 m0]),(650,[tP 1 (m2 1 1 2 1)])],
  .comb 1736 [(962,[tP 1 m0]),(650,[tP 1 (m2 0 1 2 1)])],
  .comb 1737 [(1250,[tP 1 m0]),(650,[tP 1 (m1 1 1)])],
  .divGuard 1738 1737 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 1739 [(1251,[tP 1 m0]),(650,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1740 [(1252,[tP 1 m0]),(650,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1741 [(1255,[tP 1 m0]),(650,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1742 [(362,[tP 1 m0]),(650,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 1743 [(364,[tP 1 m0]),(650,[tN 0 (m2 0 1 2 2)])],
  .comb 1744 [(1261,[tP 1 m0]),(650,[tN 0 (m1 0 2)])],
  .comb 1745 [(1290,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1746 [(1303,[tP 1 m0]),(650,[tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 1747 [(1304,[tP 1 m0]),(650,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 1748 [(1305,[tP 1 m0]),(650,[tN 0 (m2 1 3 2 1),tN 0 (m2 1 2 2 2)])],
  .comb 1749 [(1329,[tP 1 m0]),(650,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 1750 [(780,[tP 1 m0]),(650,[tN 0 (m1 2 2),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 1751 [(783,[tP 1 m0]),(650,[tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 1752 [(786,[tP 1 m0]),(650,[tP 1 (m1 0 2),tP 1 (m2 0 1 1 1)])],
  .comb 1753 [(1355,[tP 1 m0]),(650,[tP 1 (m2 2 1 3 1)])],
  .comb 1754 [(1358,[tP 1 m0]),(650,[tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 1755 [(1359,[tP 1 m0]),(650,[tN 1 (m4 0 1 1 2 2 1 3 1),tN 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1756 [(1360,[tP 1 m0]),(650,[tN 0 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 1757 [(1361,[tP 1 m0]),(650,[tN 1 (m3 0 3 1 1 3 1),tN 1 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1758 [(1362,[tP 1 m0]),(650,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 1759 [(1363,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1760 [(1366,[tP 1 m0]),(650,[tN 0 (m2 1 1 2 1)])],
  .comb 1761 [(1367,[tP 1 m0]),(650,[tN 1 (m3 0 3 1 1 2 1),tN 1 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 1762 [(1368,[tP 1 m0]),(650,[tN 0 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 1763 [(1369,[tP 1 m0]),(650,[tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 1764 [(1405,[tP 1 m0]),(650,[tN 0 (m2 1 1 3 1)])],
  .comb 1765 [(1406,[tP 1 m0]),(650,[tN 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 2 3 3 1),tN 0 (m3 0 1 2 2 3 2)])],
  .comb 1766 [(1407,[tP 1 m0]),(650,[tN 1 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 1767 [(1408,[tP 1 m0]),(650,[tP 2 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 1768 [(1462,[tP 1 m0]),(650,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 3)])],
  .comb 1769 [(1465,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 1770 [(1469,[tP 1 m0]),(650,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 1771 [(870,[tP 1 m0]),(650,[tN 0 (m2 0 1 3 1)])],
  .comb 1772 [(874,[tP 1 m0]),(650,[tP 1 (m2 0 1 2 1)])],
  .comb 1773 [(876,[tP 1 m0]),(650,[tN 0 (m2 0 1 1 1)])],
  .comb 1774 [(884,[tP 1 m0]),(650,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 1775 [(887,[tP 1 m0]),(650,[tP 1 (m2 1 1 2 2)])],
  .comb 1776 [(888,[tP 1 m0]),(650,[tN 0 (m2 0 1 1 2)])],
  .comb 1777 [(1645,[tP 1 m0]),(650,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m2 1 3 3 2),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 1778 [(1708,[tP 1 m0]),(650,[tN 0 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 1779 [(1709,[tP 1 m0]),(650,[tN 0 (m2 2 2 3 1)])],
  .comb 1780 [(1582,[tP 1 m0]),(650,[tP 1 (m2 0 1 2 2)])],
  .comb 1781 [(1583,[tP 1 m0]),(650,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1782 [(1648,[tP 1 m0]),(650,[tN 0 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 1783 [(1649,[tP 1 m0]),(650,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1784 [(1497,[tP 1 m0]),(650,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 1785 [(1498,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 1786 [(1512,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 1787 [(1520,[tP 1 m0]),(650,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m4 0 1 1 1 2 2 3 3)])],
  .comb 1788 [(1522,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])],
  .comb 1789 [(1524,[tP 1 m0]),(650,[tN 0 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 1790 [(1721,[tP 1 m0]),(650,[tN 0 (m2 2 2 3 2),tN 0 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 1791 [(1598,[tP 1 m0]),(650,[tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])],
  .comb 1792 [(1599,[tP 1 m0]),(650,[tN 0 (m2 0 1 1 3),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 1793 [(1722,[tP 1 m0]),(650,[tN 0 (m2 2 1 3 3)])],
  .comb 1794 [(1661,[tP 1 m0]),(650,[tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 1795 [(1600,[tP 1 m0]),(650,[tP 1 (m2 1 1 2 3)])],
  .comb 1796 [(1113,[tP 1 m0]),(650,[tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1797 [(1125,[tP 1 m0]),(650,[tP 1 m0])],
  .comb 1798 [(1129,[tP 1 m0]),(650,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 1799 [(1133,[tP 1 m0]),(650,[tP 1 m0])],
  .comb 1800 [(1728,[tN 0 m0]),(660,[tN 0 (m2 1 1 3 2)])],
  .comb 1801 [(947,[tN 0 m0]),(660,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1802 [(1544,[tN 0 m0]),(660,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 1803 [(1731,[tN 0 m0]),(660,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1804 [(973,[tN 0 m0]),(660,[tN 0 (m2 0 1 3 1)])],
  .comb 1805 [(368,[tN 0 m0]),(660,[tN 0 (m2 0 2 3 2)])],
  .comb 1806 [(1267,[tN 0 m0]),(660,[tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 1807 [(389,[tN 0 m0]),(660,[tN 0 (m2 0 2 3 1)])],
  .comb 1808 [(1557,[tN 0 m0]),(660,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1809 [(993,[tN 0 m0]),(660,[tN 0 (m2 1 1 2 1)])],
  .comb 1810 [(994,[tN 0 m0]),(660,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 1811 [(995,[tN 0 m0]),(660,[tP 1 (m2 0 1 2 1)])],
  .comb 1812 [(1287,[tN 0 m0]),(660,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 1813 [(1313,[tN 0 m0]),(660,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 1814 [(1315,[tN 0 m0]),(660,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 1815 [(1322,[tN 0 m0]),(660,[tN 0 (m2 0 1 1 1)])],
  .comb 1816 [(1323,[tN 0 m0]),(660,[tP 1 (m2 0 2 1 2),tP 1 (m2 0 1 1 3)])],
  .comb 1817 [(1015,[tN 0 m0]),(660,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1818 [(1018,[tN 0 m0]),(660,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 1819 [(1636,[tN 0 m0]),(660,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1820 [(1423,[tN 0 m0]),(660,[tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1821 [(889,[tN 0 m0]),(660,[tP 1 (m2 2 1 3 1)])],
  .comb 1822 [(1779,[tN 0 m0]),(660,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 1823 [(1713,[tN 0 m0]),(660,[tP 1 (m2 0 1 1 1)])],
  .comb 1824 [(895,[tN 0 m0]),(660,[tP 1 (m1 3 1)])],
  .comb 1825 [(906,[tN 0 m0]),(660,[tN 0 (m1 0 1)])],
  .comb 1826 [(1799,[tN 0 m0]),(660,[tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 1827 [(1607,[tN 0 m0]),(660,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 1828 [(1670,[tN 0 m0]),(652,[tN 0 (m2 0 1 2 2)])],
  .comb 1829 [(1609,[tN 0 m0]),(652,[tN 0 (m2 0 1 1 2)])],
  .comb 1830 [(949,[tN 0 m0]),(652,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 1831 [(958,[tN 0 m0]),(652,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1832 [(1677,[tN 0 m0]),(652,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1833 [(1260,[tN 0 m0]),(652,[tP 1 (m2 1 2 2 1)])],
  .comb 1834 [(1617,[tN 0 m0]),(652,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 1835 [(1269,[tN 0 m0]),(652,[tP 1 (m1 3 2)])],
  .comb 1836 [(984,[tN 0 m0]),(652,[tP 1 (m2 1 1 3 1)])],
  .comb 1837 [(386,[tN 0 m0]),(652,[tP 1 (m2 1 2 3 1)])],
  .comb 1838 [(1809,[tN 0 m0]),(652,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 1839 [(1279,[tN 0 m0]),(652,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])],
  .comb 1840 [(1316,[tN 0 m0]),(652,[tP 1 (m2 0 1 2 1)])],
  .comb 1841 [(1331,[tN 0 m0]),(652,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 1842 [(1332,[tN 0 m0]),(652,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk2 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step2_ok : checkStepChunk bank (deg3Guards 1) stepChunk2 = true := by
  unfold stepChunk2 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
