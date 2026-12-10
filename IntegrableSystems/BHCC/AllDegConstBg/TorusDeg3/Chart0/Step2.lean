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
  .divGuard 1404 529 2,
  .divGuard 1405 530 2,
  .divGuard 1406 531 0,
  .divGuard 1407 532 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .divGuard 1408 533 1,
  .divGuard 1409 534 1,
  .divGuard 1410 535 0,
  .divGuard 1411 536 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .divGuard 1412 537 0,
  .divGuard 1413 538 0,
  .divGuard 1414 539 1,
  .divGuard 1415 540 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .divGuard 1416 541 0,
  .divGuard 1417 542 3,
  .divGuard 1418 543 0,
  .divGuard 1419 544 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .divGuard 1420 545 2,
  .divGuard 1421 546 0,
  .divGuard 1422 547 1,
  .divGuard 1423 548 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .divGuard 1424 549 2,
  .divGuard 1425 550 2,
  .divGuard 1426 551 1,
  .divGuard 1427 552 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .divGuard 1428 553 0,
  .divGuard 1429 554 3,
  .divGuard 1430 555 1,
  .divGuard 1431 556 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .divGuard 1432 557 0,
  .divGuard 1433 558 2,
  .divGuard 1434 559 0,
  .divGuard 1435 560 0
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .divGuard 1436 561 0,
  .divGuard 1437 562 1,
  .divGuard 1438 563 1,
  .divGuard 1439 1438 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .divGuard 1440 564 0,
  .divGuard 1441 1440 1,
  .divGuard 1442 565 2,
  .divGuard 1443 1442 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .divGuard 1444 566 1,
  .divGuard 1445 1444 2,
  .divGuard 1446 567 2,
  .divGuard 1447 568 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .divGuard 1448 569 3,
  .divGuard 1449 570 0,
  .divGuard 1450 1449 1,
  .divGuard 1451 571 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .divGuard 1452 1451 3,
  .divGuard 1453 572 0,
  .divGuard 1454 573 1,
  .divGuard 1455 574 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .divGuard 1456 575 3,
  .divGuard 1457 576 1,
  .divGuard 1458 577 1,
  .divGuard 1459 578 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .divGuard 1460 579 2,
  .divGuard 1461 580 0,
  .divGuard 1462 581 3,
  .divGuard 1463 582 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .divGuard 1464 583 2,
  .divGuard 1465 584 0,
  .divGuard 1466 585 1,
  .divGuard 1467 586 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .divGuard 1468 587 0,
  .divGuard 1469 588 1,
  .divGuard 1470 589 2,
  .divGuard 1471 590 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .divGuard 1472 591 0,
  .divGuard 1473 592 1,
  .divGuard 1474 593 3,
  .divGuard 1475 594 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .divGuard 1476 595 1,
  .divGuard 1477 596 1,
  .divGuard 1478 597 2,
  .comb 1479 [(1164,[tP 1 m0]),(605,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 1480 [(1166,[tP 1 m0]),(605,[tP 1 (m1 2 1)])],
  .comb 1481 [(1169,[tP 1 m0]),(605,[tN 0 (m2 1 1 2 1)])],
  .comb 1482 [(1170,[tP 1 m0]),(605,[tP 1 (m1 0 2)])],
  .comb 1483 [(1176,[tP 1 m0]),(605,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 1484 [(1177,[tP 1 m0]),(605,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1485 [(1180,[tP 1 m0]),(605,[tN 0 (m1 2 1)])],
  .divGuard 1486 1485 3,
  .comb 1487 [(1183,[tP 1 m0]),(605,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 1488 [(943,[tP 1 m0]),(605,[tP 1 (m2 1 1 3 1)])],
  .comb 1489 [(944,[tP 1 m0]),(605,[tP 1 (m2 0 1 3 1)])],
  .comb 1490 [(1204,[tP 1 m0]),(605,[tP 1 (m1 3 2)])],
  .comb 1491 [(954,[tP 1 m0]),(605,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 1492 [(955,[tP 1 m0]),(605,[tP 1 (m2 0 1 2 1)])],
  .comb 1493 [(345,[tP 1 m0]),(605,[tP 1 (m2 2 2 3 1)])],
  .comb 1494 [(348,[tP 1 m0]),(605,[tN 0 (m2 0 2 3 1)])],
  .comb 1495 [(959,[tP 1 m0]),(605,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 1496 [(960,[tP 1 m0]),(605,[tN 0 (m2 0 1 1 1)])],
  .comb 1497 [(1229,[tP 1 m0]),(605,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1498 [(1256,[tP 1 m0]),(605,[tP 1 (m2 0 2 1 2),tP 1 (m2 0 1 1 3)])],
  .comb 1499 [(1290,[tP 1 m0]),(605,[tP 1 (m3 1 2 2 1 3 2),tP 2 (m3 1 1 2 2 3 2),tP 2 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 1500 [(1300,[tP 1 m0]),(605,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])],
  .comb 1501 [(1301,[tP 1 m0]),(605,[tN 0 (m3 1 3 2 1 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 1502 [(779,[tP 1 m0]),(605,[tN 0 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 1503 [(1308,[tP 1 m0]),(605,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 2 (m3 0 1 2 2 3 2),tP 2 (m3 0 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 1504 [(1312,[tP 1 m0]),(605,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1505 [(1313,[tP 1 m0]),(605,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 1506 [(1317,[tP 1 m0]),(605,[tN 0 (m2 1 1 2 1)])],
  .comb 1507 [(1321,[tP 1 m0]),(605,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 1508 [(1322,[tP 1 m0]),(605,[tP 1 (m3 0 3 1 1 2 1),tP 1 (m3 0 2 1 2 2 1)])],
  .comb 1509 [(797,[tP 1 m0]),(605,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])],
  .comb 1510 [(1326,[tP 1 m0]),(605,[tP 1 (m2 0 1 1 1)])],
  .comb 1511 [(1339,[tP 1 m0]),(605,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 3 3 1),tN 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 1512 [(1353,[tP 1 m0]),(605,[tN 0 (m2 0 1 2 1)])],
  .comb 1513 [(825,[tP 1 m0]),(605,[tP 1 (m2 2 1 3 1)])],
  .comb 1514 [(827,[tP 1 m0]),(605,[tP 1 (m2 1 1 3 1)])],
  .comb 1515 [(829,[tP 1 m0]),(605,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 1516 [(1409,[tP 1 m0]),(605,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 1517 [(1410,[tP 1 m0]),(605,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 1518 [(1411,[tP 1 m0]),(605,[tN 0 (m4 0 3 1 1 2 1 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 1519 [(1421,[tP 1 m0]),(605,[tP 1 (m3 0 2 1 1 2 1),tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 1520 [(1422,[tP 1 m0]),(605,[tP 1 (m2 1 2 2 2),tN 0 (m3 1 2 2 1 3 1),tP 1 (m2 1 1 2 3),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 1521 [(1425,[tP 1 m0]),(605,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1522 [(1426,[tP 1 m0]),(605,[tN 0 (m2 1 2 3 1)])],
  .comb 1523 [(1427,[tP 1 m0]),(605,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 1524 [(1428,[tP 1 m0]),(605,[tN 0 (m2 0 2 2 1)])],
  .comb 1525 [(1433,[tP 1 m0]),(605,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1526 [(1434,[tP 1 m0]),(605,[tN 0 (m2 0 2 3 1)])],
  .comb 1527 [(860,[tP 1 m0]),(605,[tP 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 1528 [(1447,[tP 1 m0]),(605,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1529 [(1448,[tP 1 m0]),(605,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1530 [(1452,[tP 1 m0]),(605,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1531 [(870,[tP 1 m0]),(605,[tP 1 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 1532 [(1465,[tP 1 m0]),(605,[tP 1 (m4 0 2 1 2 2 2 3 1),tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 2 2 3 3 1)])],
  .comb 1533 [(1466,[tP 1 m0]),(605,[tN 0 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1)])],
  .comb 1534 [(871,[tP 1 m0]),(605,[tP 1 (m2 0 2 1 1)])],
  .comb 1535 [(1467,[tP 1 m0]),(605,[tP 1 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 2 1 3 2 1 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 1536 [(1476,[tP 1 m0]),(605,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])],
  .comb 1537 [(1477,[tP 1 m0]),(605,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m2 2 3 3 1)])],
  .comb 1538 [(1478,[tP 1 m0]),(605,[tN 0 (m2 1 3 2 1),tN 0 (m2 1 2 2 2)])],
  .comb 1539 [(600,[tP 1 m0]),(605,[tP 1 (m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 1540 [(601,[tP 1 m0]),(605,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 1541 [(602,[tP 1 m0]),(605,[tN 0 (m2 0 3 1 1)])],
  .comb 1542 [(1113,[tP 1 m0]),(605,[tN 0 m0])],
  .comb 1543 [(1125,[tP 1 m0]),(605,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 1544 [(1133,[tP 1 m0]),(605,[tP 1 m0])],
  .comb 1545 [(1137,[tP 1 m0]),(605,[tN 0 m0])],
  .comb 1546 [(1163,[tN 0 m0]),(607,[tN 0 (m1 3 2)])],
  .comb 1547 [(1167,[tN 0 m0]),(607,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 1548 [(1168,[tN 0 m0]),(607,[tN 0 (m2 0 1 1 1)])],
  .comb 1549 [(1171,[tN 0 m0]),(607,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1550 [(1174,[tN 0 m0]),(607,[tN 0 (m1 1 1)])],
  .comb 1551 [(1175,[tN 0 m0]),(607,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 1552 [(1190,[tN 0 m0]),(607,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1553 [(941,[tN 0 m0]),(607,[tN 0 (m2 1 1 3 1)])],
  .comb 1554 [(942,[tN 0 m0]),(607,[tP 1 (m2 0 1 3 1)])],
  .comb 1555 [(1201,[tN 0 m0]),(607,[tN 0 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 1556 [(945,[tN 0 m0]),(607,[tP 1 (m2 1 1 3 1)])],
  .comb 1557 [(946,[tN 0 m0]),(607,[tN 0 (m2 0 1 3 1)])],
  .comb 1558 [(948,[tN 0 m0]),(607,[tN 0 (m2 0 1 2 1)])],
  .comb 1559 [(949,[tN 0 m0]),(607,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 1560 [(1208,[tN 0 m0]),(607,[tP 1 (m1 2 2)])],
  .comb 1561 [(342,[tN 0 m0]),(607,[tN 0 (m2 0 2 2 1)])],
  .comb 1562 [(1228,[tN 0 m0]),(607,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1563 [(1248,[tN 0 m0]),(607,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 1564 [(1254,[tN 0 m0]),(607,[tP 1 (m2 0 2 1 2),tP 1 (m2 0 1 1 3)])],
  .comb 1565 [(1293,[tN 0 m0]),(607,[tN 1 (m3 1 2 2 2 3 1),tN 1 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 1566 [(791,[tN 0 m0]),(607,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])],
  .comb 1567 [(1316,[tN 0 m0]),(607,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 1568 [(1323,[tN 0 m0]),(607,[tN 0 (m2 0 1 1 1)])],
  .comb 1569 [(1324,[tN 0 m0]),(607,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])],
  .comb 1570 [(1325,[tN 0 m0]),(607,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1)])],
  .comb 1571 [(1338,[tN 0 m0]),(607,[tP 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 1572 [(1340,[tN 0 m0]),(607,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 1573 [(1345,[tN 0 m0]),(607,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 1574 [(1346,[tN 0 m0]),(607,[tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2)])],
  .comb 1575 [(1352,[tN 0 m0]),(607,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 1576 [(824,[tN 0 m0]),(607,[tN 0 (m2 2 1 3 1)])],
  .comb 1577 [(1406,[tN 0 m0]),(607,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 1 1 3 2 1 3 1)])],
  .comb 1578 [(1407,[tN 0 m0]),(607,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 1 (m4 0 1 1 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 1579 [(1408,[tN 0 m0]),(607,[tN 0 (m4 0 3 1 1 2 1 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 1580 [(831,[tN 0 m0]),(607,[tP 1 (m2 1 1 2 1)])],
  .comb 1581 [(833,[tN 0 m0]),(607,[tP 1 (m2 0 1 2 1)])],
  .comb 1582 [(1416,[tN 0 m0]),(607,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 1583 [(1418,[tN 0 m0]),(607,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 1),tP 2 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 1584 [(1519,[tN 0 m0]),(607,[tP 1 (m3 0 2 1 1 2 1),tN 0 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 1585 [(1523,[tN 0 m0]),(607,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1586 [(1524,[tN 0 m0]),(607,[tN 0 (m2 0 2 2 1)])],
  .comb 1587 [(1429,[tN 0 m0]),(607,[tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 1588 [(1430,[tN 0 m0]),(607,[tN 0 (m2 1 2 3 1)])],
  .comb 1589 [(1431,[tN 0 m0]),(607,[tP 1 (m2 0 1 3 2)])],
  .comb 1590 [(857,[tN 0 m0]),(607,[tP 1 (m2 2 1 3 2)])],
  .comb 1591 [(1432,[tN 0 m0]),(607,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 1592 [(1443,[tN 0 m0]),(607,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 1593 [(1445,[tN 0 m0]),(607,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1594 [(1446,[tN 0 m0]),(607,[tN 0 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1595 [(867,[tN 0 m0]),(607,[tN 0 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 1596 [(868,[tN 0 m0]),(607,[tP 1 (m2 0 2 1 1)])],
  .comb 1597 [(1472,[tN 0 m0]),(607,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 1598 [(1473,[tN 0 m0]),(607,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 1599 [(1474,[tN 0 m0]),(607,[tN 0 (m4 0 3 1 1 2 2 3 1),tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 1600 [(1536,[tN 0 m0]),(607,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])],
  .comb 1601 [(599,[tN 0 m0]),(607,[tP 1 (m2 1 2 3 2)])],
  .comb 1602 [(1541,[tN 0 m0]),(607,[tN 0 (m2 0 3 1 1)])],
  .comb 1603 [(603,[tN 0 m0]),(607,[tP 1 (m2 0 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 1604 [(1067,[tN 0 m0]),(607,[tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1605 [(1098,[tN 0 m0]),(607,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1606 [(1129,[tN 0 m0]),(607,[tP 1 m0])],
  .comb 1607 [(1160,[tN 0 m0]),(609,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 1608 [(1161,[tN 0 m0]),(609,[tN 0 (m1 2 2)])],
  .comb 1609 [(1162,[tN 0 m0]),(609,[tP 1 (m1 0 2)])],
  .comb 1610 [(1181,[tN 0 m0]),(609,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1611 [(1182,[tN 0 m0]),(609,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 1612 [(933,[tN 0 m0]),(609,[tN 0 (m2 2 1 3 1)])],
  .comb 1613 [(934,[tN 0 m0]),(609,[tN 0 (m2 0 1 3 1)])],
  .comb 1614 [(1189,[tN 0 m0]),(609,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1615 [(936,[tN 0 m0]),(609,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 1616 [(938,[tN 0 m0]),(609,[tN 0 (m2 0 1 3 1)])],
  .comb 1617 [(939,[tN 0 m0]),(609,[tP 1 (m2 0 1 2 1)])],
  .comb 1618 [(940,[tN 0 m0]),(609,[tN 0 (m2 0 1 2 1)])],
  .comb 1619 [(327,[tN 0 m0]),(609,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 1620 [(1199,[tN 0 m0]),(609,[tN 0 (m1 2 2)])],
  .comb 1621 [(1200,[tN 0 m0]),(609,[tP 1 (m1 0 2)])],
  .comb 1622 [(1227,[tN 0 m0]),(609,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1623 [(1243,[tN 0 m0]),(609,[tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 1624 [(1244,[tN 0 m0]),(609,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 1625 [(1245,[tN 0 m0]),(609,[tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])],
  .comb 1626 [(1246,[tN 0 m0]),(609,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 1627 [(1247,[tN 0 m0]),(609,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 1628 [(1287,[tN 0 m0]),(609,[tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 1629 [(1289,[tN 0 m0]),(609,[tN 0 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 1630 [(764,[tN 0 m0]),(609,[tP 1 (m1 1 2),tP 1 (m2 1 1 2 1)])],
  .comb 1631 [(773,[tN 0 m0]),(609,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 1632 [(1309,[tN 0 m0]),(609,[tP 1 (m2 2 1 3 1)])],
  .comb 1633 [(1311,[tN 0 m0]),(609,[tN 0 (m3 0 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 2 3 1),tN 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1634 [(1314,[tN 0 m0]),(609,[tN 0 (m2 0 1 2 1)])],
  .comb 1635 [(1315,[tN 0 m0]),(609,[tP 1 (m3 0 2 1 2 2 1),tP 2 (m3 0 1 1 3 2 1),tP 2 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 1636 [(1347,[tN 0 m0]),(609,[tP 1 (m2 0 1 3 1)])],
  .comb 1637 [(1348,[tN 0 m0]),(609,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 1638 [(1349,[tN 0 m0]),(609,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2)])],
  .comb 1639 [(1350,[tN 0 m0]),(609,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m3 0 1 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 1640 [(1351,[tN 0 m0]),(609,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 1641 [(1399,[tN 0 m0]),(609,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 3)])],
  .comb 1642 [(1402,[tN 0 m0]),(609,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 1643 [(1403,[tN 0 m0]),(609,[tP 2 (m4 0 2 1 2 2 1 3 1),tP 2 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 1644 [(826,[tN 0 m0]),(609,[tN 0 (m2 1 1 3 1)])],
  .comb 1645 [(830,[tN 0 m0]),(609,[tP 1 (m2 1 1 2 1)])],
  .comb 1646 [(835,[tN 0 m0]),(609,[tN 0 (m2 0 1 1 1)])],
  .comb 1647 [(1420,[tN 0 m0]),(609,[tP 1 (m4 0 2 1 2 2 1 3 1),tP 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 1648 [(1423,[tN 0 m0]),(609,[tP 1 (m2 1 1 3 2)])],
  .comb 1649 [(1424,[tN 0 m0]),(609,[tP 1 (m2 2 2 3 1)])],
  .comb 1650 [(854,[tN 0 m0]),(609,[tP 1 (m2 1 1 2 2)])],
  .comb 1651 [(856,[tN 0 m0]),(609,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 1652 [(1589,[tN 0 m0]),(609,[tN 0 (m2 0 1 3 2)])],
  .comb 1653 [(1591,[tN 0 m0]),(609,[tP 1 (m2 0 2 3 1)])],
  .comb 1654 [(1525,[tN 0 m0]),(609,[tP 1 (m2 0 1 2 2)])],
  .comb 1655 [(1526,[tN 0 m0]),(609,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 1656 [(1437,[tN 0 m0]),(609,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 2 2 3 2)])],
  .comb 1657 [(1439,[tN 0 m0]),(609,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 1658 [(1441,[tN 0 m0]),(609,[tP 1 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1659 [(1468,[tN 0 m0]),(609,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 1660 [(1470,[tN 0 m0]),(609,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 1661 [(1471,[tN 0 m0]),(609,[tN 0 (m4 0 2 1 2 2 2 3 1),tN 0 (m4 0 2 1 1 2 3 3 1),tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 1662 [(1475,[tN 0 m0]),(609,[tP 1 (m2 2 2 3 2),tP 1 (m2 2 1 3 3)])],
  .comb 1663 [(598,[tN 0 m0]),(609,[tP 1 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 1664 [(1540,[tN 0 m0]),(609,[tN 0 (m2 0 2 2 2)])],
  .comb 1665 [(1603,[tN 0 m0]),(609,[tN 0 (m2 0 2 3 2)])],
  .comb 1666 [(1090,[tN 0 m0]),(609,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 1667 [(1094,[tN 0 m0]),(609,[tN 0 (m2 0 2 1 1),tN 0 (m2 0 1 1 2),tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 1668 [(1101,[tN 0 m0]),(609,[tP 1 (m1 2 1)])],
  .comb 1669 [(1105,[tN 0 m0]),(609,[tN 0 m0])],
  .comb 1670 [(1109,[tN 0 m0]),(609,[tP 1 m0])],
  .comb 1671 [(1156,[tP 1 m0]),(611,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 1672 [(1157,[tP 1 m0]),(611,[tN 0 (m1 2 2)])],
  .comb 1673 [(1159,[tP 1 m0]),(611,[tN 0 (m1 1 1)])],
  .comb 1674 [(925,[tP 1 m0]),(611,[tN 0 (m2 2 1 3 1)])],
  .comb 1675 [(926,[tP 1 m0]),(611,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 1676 [(928,[tP 1 m0]),(611,[tP 1 (m2 1 1 3 1)])],
  .comb 1677 [(929,[tP 1 m0]),(611,[tN 0 (m2 0 1 3 1)])],
  .comb 1678 [(930,[tP 1 m0]),(611,[tP 1 (m2 1 1 2 1)])],
  .comb 1679 [(931,[tP 1 m0]),(611,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 1680 [(1186,[tP 1 m0]),(611,[tP 1 (m1 1 1)])],
  .divGuard 1681 1680 0,
  .comb 1682 [(1187,[tP 1 m0]),(611,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1683 [(1188,[tP 1 m0]),(611,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 1684 [(1191,[tP 1 m0]),(611,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1685 [(322,[tP 1 m0]),(611,[tN 0 (m2 0 1 3 2)])],
  .comb 1686 [(324,[tP 1 m0]),(611,[tN 0 (m2 0 1 2 2)])],
  .comb 1687 [(1197,[tP 1 m0]),(611,[tN 0 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 1688 [(1226,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1689 [(1239,[tP 1 m0]),(611,[tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])],
  .comb 1690 [(1240,[tP 1 m0]),(611,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 1691 [(1241,[tP 1 m0]),(611,[tN 0 (m2 1 3 2 1),tN 0 (m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 1692 [(1265,[tP 1 m0]),(611,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 1693 [(740,[tP 1 m0]),(611,[tN 0 (m1 2 2),tN 0 (m2 2 1 3 1)])],
  .comb 1694 [(746,[tP 1 m0]),(611,[tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 1695 [(749,[tP 1 m0]),(611,[tP 1 (m1 0 2),tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 1696 [(1291,[tP 1 m0]),(611,[tP 1 (m2 2 1 3 1)])],
  .comb 1697 [(1294,[tP 1 m0]),(611,[tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 1698 [(1295,[tP 1 m0]),(611,[tN 1 (m4 0 1 1 2 2 1 3 1),tN 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1699 [(1296,[tP 1 m0]),(611,[tN 0 (m3 1 1 2 3 3 1),tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 1700 [(1297,[tP 1 m0]),(611,[tN 1 (m3 0 3 1 1 3 1),tN 1 (m3 0 2 1 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1701 [(1298,[tP 1 m0]),(611,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1702 [(1299,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1703 [(1302,[tP 1 m0]),(611,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 1704 [(1303,[tP 1 m0]),(611,[tN 1 (m3 0 3 1 1 2 1),tN 1 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2)])],
  .comb 1705 [(1304,[tP 1 m0]),(611,[tN 0 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 1706 [(1305,[tP 1 m0]),(611,[tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 1707 [(1341,[tP 1 m0]),(611,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 1708 [(1342,[tP 1 m0]),(611,[tN 1 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 2 3 3 1),tN 0 (m3 0 1 2 2 3 2)])],
  .comb 1709 [(1343,[tP 1 m0]),(611,[tN 1 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1710 [(1344,[tP 1 m0]),(611,[tP 2 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 1711 [(1398,[tP 1 m0]),(611,[tP 1 (m4 0 1 1 1 2 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 1712 [(1401,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 1713 [(1405,[tP 1 m0]),(611,[tP 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 1714 [(828,[tP 1 m0]),(611,[tN 0 (m2 0 1 3 1)])],
  .comb 1715 [(832,[tP 1 m0]),(611,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 1716 [(834,[tP 1 m0]),(611,[tN 0 (m2 0 1 1 1)])],
  .comb 1717 [(844,[tP 1 m0]),(611,[tN 0 (m2 2 1 3 2)])],
  .comb 1718 [(846,[tP 1 m0]),(611,[tP 1 (m2 1 1 2 2)])],
  .comb 1719 [(847,[tP 1 m0]),(611,[tN 0 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 1720 [(1520,[tP 1 m0]),(611,[tP 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 2 3 1),tP 1 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1721 [(1648,[tP 1 m0]),(611,[tN 0 (m2 1 1 3 2)])],
  .comb 1722 [(1649,[tP 1 m0]),(611,[tN 0 (m2 2 2 3 1)])],
  .comb 1723 [(1521,[tP 1 m0]),(611,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 1724 [(1522,[tP 1 m0]),(611,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1725 [(1587,[tP 1 m0]),(611,[tN 0 (m2 0 1 3 2)])],
  .comb 1726 [(1588,[tP 1 m0]),(611,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1727 [(1435,[tP 1 m0]),(611,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 1728 [(1436,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 1729 [(1450,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 1730 [(1458,[tP 1 m0]),(611,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 3 3 2),tP 1 (m4 0 1 1 1 2 2 3 3)])],
  .comb 1731 [(1460,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 1732 [(1462,[tP 1 m0]),(611,[tN 0 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 1733 [(1662,[tP 1 m0]),(611,[tN 0 (m2 2 2 3 2),tN 0 (m2 2 1 3 3)])],
  .comb 1734 [(1537,[tP 1 m0]),(611,[tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])],
  .comb 1735 [(1538,[tP 1 m0]),(611,[tN 0 (m2 0 1 1 3),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 1736 [(1663,[tP 1 m0]),(611,[tN 0 (m2 2 1 3 3)])],
  .comb 1737 [(1601,[tP 1 m0]),(611,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 1738 [(1539,[tP 1 m0]),(611,[tP 1 (m2 1 1 2 3)])],
  .comb 1739 [(1055,[tP 1 m0]),(611,[tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 1740 [(1063,[tP 1 m0]),(611,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1741 [(1071,[tP 1 m0]),(611,[tP 1 m0])],
  .comb 1742 [(1075,[tP 1 m0]),(611,[tN 0 m0])],
  .comb 1743 [(1079,[tP 1 m0]),(611,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 1744 [(1671,[tN 0 m0]),(621,[tN 0 (m2 1 1 3 2)])],
  .comb 1745 [(915,[tN 0 m0]),(621,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1746 [(1482,[tN 0 m0]),(621,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1747 [(1674,[tN 0 m0]),(621,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 1748 [(935,[tN 0 m0]),(621,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1749 [(328,[tN 0 m0]),(621,[tN 0 (m2 0 2 3 2)])],
  .comb 1750 [(1203,[tN 0 m0]),(621,[tP 1 (m1 3 2)])],
  .comb 1751 [(349,[tN 0 m0]),(621,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 1752 [(1495,[tN 0 m0]),(621,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1753 [(961,[tN 0 m0]),(621,[tP 1 (m2 0 1 2 1)])],
  .comb 1754 [(1223,[tN 0 m0]),(621,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 1755 [(1249,[tN 0 m0]),(621,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 1756 [(1251,[tN 0 m0]),(621,[tP 1 (m2 1 1 3 1)])],
  .comb 1757 [(1258,[tN 0 m0]),(621,[tN 0 (m2 0 1 1 1)])],
  .comb 1758 [(1259,[tN 0 m0]),(621,[tP 1 (m2 0 2 1 2),tP 1 (m2 0 1 1 3)])],
  .comb 1759 [(975,[tN 0 m0]),(621,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 1760 [(776,[tN 0 m0]),(621,[tP 1 m0])],
  .comb 1761 [(1575,[tN 0 m0]),(621,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1762 [(1359,[tN 0 m0]),(621,[tP 1 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1763 [(820,[tN 0 m0]),(621,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 1764 [(848,[tN 0 m0]),(621,[tP 1 (m2 2 1 3 1)])],
  .comb 1765 [(850,[tN 0 m0]),(621,[tN 0 (m1 0 1)])],
  .comb 1766 [(1722,[tN 0 m0]),(621,[tP 1 (m2 1 1 3 1)])],
  .comb 1767 [(1650,[tN 0 m0]),(621,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 1768 [(1654,[tN 0 m0]),(621,[tP 1 (m2 0 1 1 1)])],
  .comb 1769 [(859,[tN 0 m0]),(621,[tP 1 (m1 3 1)])],
  .comb 1770 [(1743,[tN 0 m0]),(621,[tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1771 [(1545,[tN 0 m0]),(621,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 1772 [(1608,[tN 0 m0]),(613,[tN 0 (m2 0 1 2 2)])],
  .comb 1773 [(1547,[tN 0 m0]),(613,[tN 0 (m2 0 1 1 2)])],
  .comb 1774 [(917,[tN 0 m0]),(613,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1775 [(927,[tN 0 m0]),(613,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 1776 [(1615,[tN 0 m0]),(613,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1777 [(1196,[tN 0 m0]),(613,[tP 1 (m2 1 2 2 1)])],
  .comb 1778 [(1556,[tN 0 m0]),(613,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1779 [(1205,[tN 0 m0]),(613,[tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 1780 [(951,[tN 0 m0]),(613,[tP 1 (m2 1 1 3 1)])],
  .comb 1781 [(956,[tN 0 m0]),(613,[tN 0 (m2 1 1 2 1)])],
  .comb 1782 [(346,[tN 0 m0]),(613,[tP 1 (m2 1 2 3 1)])],
  .comb 1783 [(1215,[tN 0 m0]),(613,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 1784 [(1252,[tN 0 m0]),(613,[tP 1 (m2 0 1 2 1)])],
  .comb 1785 [(1267,[tN 0 m0]),(613,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 1786 [(1268,[tN 0 m0]),(613,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 1787 [(1269,[tN 0 m0]),(613,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 1788 [(972,[tN 0 m0]),(613,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 1789 [(973,[tN 0 m0]),(613,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 1790 [(1632,[tN 0 m0]),(613,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 2 (m3 0 1 2 2 3 2),tP 2 (m3 0 1 2 1 3 3)])],
  .comb 1791 [(1506,[tN 0 m0]),(613,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 1792 [(1360,[tN 0 m0]),(613,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1793 [(814,[tN 0 m0]),(613,[tP 1 (m1 2 1)])],
  .comb 1794 [(840,[tN 0 m0]),(613,[tN 0 (m1 2 1)])],
  .divGuard 1795 1794 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 1796 [(841,[tN 0 m0]),(613,[tP 1 (m2 2 1 3 1)])],
  .comb 1797 [(843,[tN 0 m0]),(613,[tP 1 (m2 1 1 3 1)])],
  .comb 1798 [(1717,[tN 0 m0]),(613,[tP 1 (m2 0 1 3 1)])],
  .comb 1799 [(1721,[tN 0 m0]),(613,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 1800 [(1725,[tN 0 m0]),(613,[tP 1 (m2 0 1 1 1)])],
  .comb 1801 [(152,[tN 0 m0]),(613,[tN 0 (m2 2 2 3 1)])],
  .comb 1802 [(1669,[tN 0 m0]),(613,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1),tN 0 (m2 0 1 3 2)])],
  .comb 1803 [(1607,[tN 0 m0]),(615,[tP 1 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk2 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step2_ok : checkStepChunk bank (deg3Guards 0) stepChunk2 = true := by
  unfold stepChunk2 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
