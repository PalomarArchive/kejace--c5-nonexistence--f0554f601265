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
  .comb 1804 [(913,[tN 0 m0]),(615,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1805 [(1481,[tN 0 m0]),(615,[tP 1 (m2 0 1 1 2)])],
  .comb 1806 [(924,[tN 0 m0]),(615,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1807 [(1612,[tN 0 m0]),(615,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 1808 [(315,[tN 0 m0]),(615,[tP 1 (m3 0 1 1 2 3 2)])],
  .comb 1809 [(321,[tN 0 m0]),(615,[tN 0 (m2 1 2 3 2)])],
  .comb 1810 [(1202,[tN 0 m0]),(615,[tN 0 (m1 3 2)])],
  .comb 1811 [(1780,[tN 0 m0]),(615,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 1812 [(952,[tN 0 m0]),(615,[tN 0 (m2 0 1 3 1)])],
  .comb 1813 [(1491,[tN 0 m0]),(615,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1814 [(1781,[tN 0 m0]),(615,[tP 1 (m2 1 1 2 1)])],
  .comb 1815 [(1782,[tN 0 m0]),(615,[tN 0 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 1816 [(1222,[tN 0 m0]),(615,[tP 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 1817 [(967,[tN 0 m0]),(615,[tP 1 (m2 1 2 3 1)])],
  .comb 1818 [(1250,[tN 0 m0]),(615,[tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 1819 [(1756,[tN 0 m0]),(615,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 1820 [(1786,[tN 0 m0]),(615,[tN 0 (m2 0 1 1 1)])],
  .comb 1821 [(1787,[tN 0 m0]),(615,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 1822 [(1567,[tN 0 m0]),(615,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1823 [(1510,[tN 0 m0]),(615,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 1824 [(1357,[tN 0 m0]),(615,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1825 [(836,[tN 0 m0]),(615,[tP 1 (m2 2 1 3 1)])],
  .comb 1826 [(838,[tN 0 m0]),(615,[tP 1 (m1 3 1)])],
  .comb 1827 [(1718,[tN 0 m0]),(615,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 1828 [(1766,[tN 0 m0]),(615,[tN 0 (m2 0 1 3 1)])],
  .comb 1829 [(1723,[tN 0 m0]),(615,[tN 0 (m2 0 1 1 1)])],
  .comb 1830 [(858,[tN 0 m0]),(615,[tP 1 (m1 3 1)])],
  .comb 1831 [(1737,[tN 0 m0]),(615,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 1832 [(1801,[tN 0 m0]),(615,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1833 [(1670,[tN 0 m0]),(615,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1834 [(1544,[tN 0 m0]),(615,[tN 0 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2)])],
  .comb 1835 [(1546,[tP 1 m0]),(617,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 1836 [(1479,[tP 1 m0]),(617,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1837 [(1480,[tP 1 m0]),(617,[tN 0 (m2 0 1 2 1)])],
  .comb 1838 [(911,[tP 1 m0]),(617,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1839 [(923,[tP 1 m0]),(617,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 1840 [(1553,[tP 1 m0]),(617,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1841 [(1195,[tP 1 m0]),(617,[tP 1 (m2 2 1 3 2)])],
  .comb 1842 [(1488,[tP 1 m0]),(617,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1843 [(1810,[tP 1 m0]),(617,[tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 1844 [(1779,[tP 1 m0]),(617,[tN 0 (m2 2 1 3 1)])],
  .comb 1845 [(1214,[tP 1 m0]),(617,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 1846 [(966,[tP 1 m0]),(617,[tN 0 (m2 1 1 3 2)])],
  .comb 1847 [(1818,[tP 1 m0]),(617,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 1848 [(1819,[tP 1 m0]),(617,[tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])],
  .comb 1849 [(1784,[tP 1 m0]),(617,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 1850 [(1785,[tP 1 m0]),(617,[tN 0 (m2 0 1 2 1)])],
  .comb 1851 [(1790,[tP 1 m0]),(617,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 1852 [(1822,[tP 1 m0]),(617,[tN 0 (m3 0 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 2 3 1),tN 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1853 [(1791,[tP 1 m0]),(617,[tN 0 (m3 0 2 1 2 2 1),tN 1 (m3 0 1 1 3 2 1),tN 1 (m3 0 1 1 2 2 2)])],
  .comb 1854 [(1761,[tP 1 m0]),(617,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2)])],
  .comb 1855 [(1512,[tP 1 m0]),(617,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 1856 [(1793,[tP 1 m0]),(617,[tP 1 (m1 2 1)])],
  .comb 1857 [(842,[tP 1 m0]),(617,[tN 0 (m2 1 1 3 1)])],
  .comb 1858 [(845,[tP 1 m0]),(617,[tN 0 (m2 1 1 2 1)])],
  .comb 1859 [(1719,[tP 1 m0]),(617,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 1860 [(987,[tP 1 m0]),(617,[tP 1 (m2 1 1 3 2)])],
  .comb 1861 [(1724,[tP 1 m0]),(617,[tP 1 (m2 0 1 2 1)])],
  .comb 1862 [(1726,[tP 1 m0]),(617,[tN 0 (m2 0 1 3 1)])],
  .comb 1863 [(1830,[tP 1 m0]),(617,[tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 1864 [(991,[tP 1 m0]),(617,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1865 [(887,[tP 1 m0]),(617,[tP 1 (m2 2 1 3 1),tN 0 (m1 3 2)])],
  .comb 1866 [(1059,[tP 1 m0]),(617,[tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])],
  .comb 1867 [(1542,[tP 1 m0]),(617,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 1868 [(1672,[tN 0 m0]),(619,[tP 1 (m2 1 1 2 2)])],
  .comb 1869 [(1548,[tN 0 m0]),(619,[tN 0 (m2 0 2 2 1)])],
  .comb 1870 [(918,[tN 0 m0]),(619,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1871 [(1676,[tN 0 m0]),(619,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 1872 [(937,[tN 0 m0]),(619,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1873 [(318,[tN 0 m0]),(619,[tP 1 (m3 0 2 1 2 2 1)])],
  .comb 1874 [(330,[tN 0 m0]),(619,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 1875 [(1557,[tN 0 m0]),(619,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 1876 [(1206,[tN 0 m0]),(619,[tP 1 (m1 3 2)])],
  .comb 1877 [(1812,[tN 0 m0]),(619,[tP 1 (m2 1 1 3 1)])],
  .comb 1878 [(957,[tN 0 m0]),(619,[tP 1 (m2 0 1 2 1)])],
  .comb 1879 [(1751,[tN 0 m0]),(619,[tP 1 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 1880 [(1753,[tN 0 m0]),(619,[tN 0 (m2 0 1 2 1)])],
  .comb 1881 [(1217,[tN 0 m0]),(619,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1882 [(968,[tN 0 m0]),(619,[tP 1 (m2 0 2 3 1)])],
  .comb 1883 [(969,[tN 0 m0]),(619,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 1884 [(970,[tN 0 m0]),(619,[tP 1 (m2 0 1 2 2)])],
  .comb 1885 [(1849,[tN 0 m0]),(619,[tN 0 (m2 1 1 2 1)])],
  .comb 1886 [(1757,[tN 0 m0]),(619,[tN 0 (m2 0 2 1 2),tN 0 (m2 0 1 1 3)])],
  .comb 1887 [(1758,[tN 0 m0]),(619,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 1888 [(1266,[tN 0 m0]),(619,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 1889 [(1696,[tN 0 m0]),(619,[tN 0 (m3 1 2 2 1 3 2),tN 1 (m3 1 1 2 2 3 2),tN 1 (m3 1 1 2 1 3 3)])],
  .comb 1890 [(1568,[tN 0 m0]),(619,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1)])],
  .comb 1891 [(1855,[tN 0 m0]),(619,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 1892 [(1361,[tN 0 m0]),(619,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1893 [(816,[tN 0 m0]),(619,[tP 1 (m1 2 1)])],
  .comb 1894 [(1763,[tN 0 m0]),(619,[tN 0 (m1 0 2)])],
  .comb 1895 [(851,[tN 0 m0]),(619,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 1896 [(1799,[tN 0 m0]),(619,[tN 0 (m2 1 1 2 1)])],
  .comb 1897 [(853,[tN 0 m0]),(619,[tP 1 (m2 0 1 3 1)])],
  .comb 1898 [(1652,[tN 0 m0]),(619,[tN 0 (m2 0 1 1 1)])],
  .comb 1899 [(997,[tN 0 m0]),(619,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 1900 [(1742,[tN 0 m0]),(619,[tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])],
  .comb 1901 [(1606,[tN 0 m0]),(619,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 1902 [(1744,[tP 1 m0]),(631,[tP 1 (m2 1 1 3 2)])],
  .comb 1903 [(916,[tP 1 m0]),(631,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 1904 [(1746,[tP 1 m0]),(631,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1905 [(1675,[tP 1 m0]),(631,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1906 [(316,[tP 1 m0]),(631,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 1907 [(1685,[tP 1 m0]),(631,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 1908 [(950,[tP 1 m0]),(631,[tP 1 (m2 0 1 3 1)])],
  .comb 1909 [(340,[tP 1 m0]),(631,[tP 1 (m2 0 2 3 2)])],
  .comb 1910 [(344,[tP 1 m0]),(631,[tP 1 (m2 2 1 3 2)])],
  .comb 1911 [(1494,[tP 1 m0]),(631,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 1912 [(350,[tP 1 m0]),(631,[tP 1 (m2 0 2 3 1)])],
  .comb 1913 [(1496,[tP 1 m0]),(631,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1914 [(962,[tP 1 m0]),(631,[tN 0 (m2 0 1 1 1)])],
  .comb 1915 [(1224,[tP 1 m0]),(631,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 1916 [(1755,[tP 1 m0]),(631,[tP 1 (m2 2 3 3 1),tP 1 (m2 2 2 3 2)])],
  .comb 1917 [(1847,[tP 1 m0]),(631,[tP 1 (m2 2 1 3 1)])],
  .comb 1918 [(1257,[tP 1 m0]),(631,[tP 1 (m2 0 1 2 1)])],
  .comb 1919 [(1887,[tP 1 m0]),(631,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 1920 [(977,[tP 1 m0]),(631,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1921 [(978,[tP 1 m0]),(631,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 1922 [(794,[tP 1 m0]),(631,[tP 1 m0])],
  .comb 1923 [(800,[tP 1 m0]),(631,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 1924 [(980,[tP 1 m0]),(631,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1925 [(1636,[tP 1 m0]),(631,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1926 [(1358,[tP 1 m0]),(631,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 2)])],
  .comb 1927 [(821,[tP 1 m0]),(631,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 1928 [(1585,[tP 1 m0]),(631,[tP 1 (m2 0 1 2 1)])],
  .comb 1929 [(1862,[tP 1 m0]),(631,[tN 0 (m2 2 1 3 1)])],
  .comb 1930 [(861,[tP 1 m0]),(631,[tP 1 (m2 1 1 3 1)])],
  .comb 1931 [(862,[tP 1 m0]),(631,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 1932 [(1595,[tP 1 m0]),(631,[tN 0 (m2 1 1 2 1)])],
  .comb 1933 [(999,[tP 1 m0]),(631,[tP 1 (m2 1 2 3 1)])],
  .comb 1934 [(869,[tP 1 m0]),(631,[tN 0 (m2 2 1 3 2)])],
  .comb 1935 [(1001,[tP 1 m0]),(631,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 1936 [(872,[tP 1 m0]),(631,[tN 0 (m2 0 2 1 1)])],
  .comb 1937 [(1665,[tP 1 m0]),(631,[tP 1 (m3 0 2 2 1 3 2),tP 1 (m2 0 2 3 3)])],
  .comb 1938 [(883,[tP 1 m0]),(631,[tP 1 (m2 0 1 3 1),tN 0 (m2 1 1 3 1)])],
  .comb 1939 [(1770,[tP 1 m0]),(631,[tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2),tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 1940 [(1771,[tP 1 m0]),(631,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2)])],
  .comb 1941 [(1803,[tN 0 m0]),(633,[tN 0 (m2 1 1 3 2)])],
  .comb 1942 [(914,[tN 0 m0]),(633,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1943 [(1805,[tN 0 m0]),(633,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 1944 [(1613,[tN 0 m0]),(633,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1945 [(314,[tN 0 m0]),(633,[tP 1 (m3 1 1 2 2 3 2)])],
  .comb 1946 [(1619,[tN 0 m0]),(633,[tP 1 (m2 2 2 3 2)])],
  .comb 1947 [(1908,[tN 0 m0]),(633,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 1948 [(339,[tN 0 m0]),(633,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 1949 [(1877,[tN 0 m0]),(633,[tN 0 (m2 1 1 3 1)])],
  .comb 1950 [(953,[tN 0 m0]),(633,[tN 0 (m2 0 1 3 1)])],
  .comb 1951 [(1492,[tN 0 m0]),(633,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 1952 [(1910,[tN 0 m0]),(633,[tP 1 (m2 2 1 3 2)])],
  .comb 1953 [(1493,[tN 0 m0]),(633,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 1954 [(1878,[tN 0 m0]),(633,[tN 0 (m2 0 1 2 1)])],
  .comb 1955 [(958,[tN 0 m0]),(633,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 1956 [(347,[tN 0 m0]),(633,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1957 [(1218,[tN 0 m0]),(633,[tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1958 [(1916,[tN 0 m0]),(633,[tN 0 (m2 2 1 3 1)])],
  .comb 1959 [(1917,[tN 0 m0]),(633,[tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 1960 [(1255,[tN 0 m0]),(633,[tN 0 (m2 1 1 2 1)])],
  .comb 1961 [(1821,[tN 0 m0]),(633,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 1962 [(976,[tN 0 m0]),(633,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1963 [(1922,[tN 0 m0]),(633,[tN 0 (m1 2 2),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 1964 [(1924,[tN 0 m0]),(633,[tN 0 (m1 0 1)])],
  .comb 1965 [(1823,[tN 0 m0]),(633,[tP 2 (m3 0 3 1 1 2 1),tP 2 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])],
  .comb 1966 [(1707,[tN 0 m0]),(633,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1967 [(1355,[tN 0 m0]),(633,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 1968 [(818,[tN 0 m0]),(633,[tN 0 (m1 1 1)])],
  .comb 1969 [(819,[tN 0 m0]),(633,[tN 0 (m2 0 1 1 1)])],
  .comb 1970 [(1586,[tN 0 m0]),(633,[tN 0 (m2 1 1 2 1)])],
  .comb 1971 [(1653,[tN 0 m0]),(633,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 1972 [(1596,[tN 0 m0]),(633,[tP 1 (m2 0 1 2 1)])],
  .comb 1973 [(1934,[tN 0 m0]),(633,[tP 1 (m1 3 1)])],
  .comb 1974 [(889,[tN 0 m0]),(633,[tP 1 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 1975 [(1833,[tN 0 m0]),(633,[tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 1976 [(1834,[tN 0 m0]),(633,[tP 1 (m2 0 2 2 1),tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2)])],
  .comb 1977 [(1772,[tP 1 m0]),(647,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1978 [(1773,[tP 1 m0]),(647,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1979 [(920,[tP 1 m0]),(647,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 1980 [(1617,[tP 1 m0]),(647,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1981 [(1193,[tP 1 m0]),(647,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 1982 [(1620,[tP 1 m0]),(647,[tP 1 (m2 2 2 3 1)])],
  .comb 1983 [(1558,[tP 1 m0]),(647,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 1984 [(1560,[tP 1 m0]),(647,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1985 [(1210,[tP 1 m0]),(647,[tP 1 (m2 1 1 2 2)])],
  .comb 1986 [(1212,[tP 1 m0]),(647,[tN 0 (m1 2 2)])],
  .comb 1987 [(1213,[tP 1 m0]),(647,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 1988 [(963,[tP 1 m0]),(647,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1989 [(1220,[tP 1 m0]),(647,[tN 0 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 1990 [(1960,[tP 1 m0]),(647,[tP 1 (m2 1 1 3 1)])],
  .comb 1991 [(1888,[tP 1 m0]),(647,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 1992 [(1850,[tP 1 m0]),(647,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 1993 [(1820,[tP 1 m0]),(647,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1994 [(1703,[tP 1 m0]),(647,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1995 [(1851,[tP 1 m0]),(647,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 1996 [(1363,[tP 1 m0]),(647,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 1997 [(823,[tP 1 m0]),(647,[tN 0 (m1 1 1)])],
  .comb 1998 [(1970,[tP 1 m0]),(647,[tP 1 (m2 1 1 3 1)])],
  .comb 1999 [(1655,[tP 1 m0]),(647,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 2000 [(1534,[tP 1 m0]),(647,[tN 0 (m2 0 1 3 1)])],
  .comb 2001 [(876,[tP 1 m0]),(647,[tP 1 (m1 1 1)])],
  .divGuard 2002 2001 0,
  .comb 2003 [(877,[tP 1 m0]),(647,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 2004 [(879,[tP 1 m0]),(647,[tN 0 (m2 0 1 1 1)])],
  .comb 2005 [(1738,[tP 1 m0]),(647,[tP 1 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 2006 [(881,[tP 1 m0]),(647,[tN 0 (m2 1 1 2 2)])],
  .comb 2007 [(1802,[tP 1 m0]),(647,[tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 2008 [(1673,[tP 1 m0]),(629,[tP 1 (m2 1 1 3 1)])],
  .comb 2009 [(1609,[tP 1 m0]),(629,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2010 [(919,[tP 1 m0]),(629,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2011 [(1677,[tP 1 m0]),(629,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 2012 [(1616,[tP 1 m0]),(629,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2013 [(947,[tP 1 m0]),(629,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2014 [(1207,[tP 1 m0]),(629,[tN 0 (m1 3 2)])],
  .comb 2015 [(1950,[tP 1 m0]),(629,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 2016 [(1209,[tP 1 m0]),(629,[tN 0 (m2 0 2 1 1)])],
  .comb 2017 [(1956,[tP 1 m0]),(629,[tN 0 (m2 2 2 3 1)])],
  .comb 2018 [(1955,[tP 1 m0]),(629,[tN 0 (m2 0 1 2 1)])],
  .comb 2019 [(1912,[tP 1 m0]),(629,[tP 1 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 2020 [(1914,[tP 1 m0]),(629,[tN 0 (m2 0 1 1 1)])],
  .comb 2021 [(1219,[tP 1 m0]),(629,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])],
  .comb 2022 [(1990,[tP 1 m0]),(629,[tN 0 (m2 1 2 2 2),tN 0 (m2 1 1 2 3)])],
  .comb 2023 [(1918,[tP 1 m0]),(629,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 2024 [(1919,[tP 1 m0]),(629,[tN 0 (m2 0 1 2 1)])],
  .comb 2025 [(1961,[tP 1 m0]),(629,[tP 1 (m2 1 1 2 1)])],
  .comb 2026 [(1994,[tP 1 m0]),(629,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 1 2 3 3 1)])],
  .comb 2027 [(1634,[tP 1 m0]),(629,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 2028 [(979,[tP 1 m0]),(629,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2029 [(1965,[tP 1 m0]),(629,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2030 [(1923,[tP 1 m0]),(629,[tN 0 m0])],
  .comb 2031 [(1966,[tP 1 m0]),(629,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 3 3 1),tN 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 2032 [(1925,[tP 1 m0]),(629,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 1 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 2 3 2)])],
  .comb 2033 [(1362,[tP 1 m0]),(629,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2034 [(1367,[tP 1 m0]),(629,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2035 [(1968,[tP 1 m0]),(629,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 2036 [(1969,[tP 1 m0]),(629,[tN 0 (m2 0 1 1 1)])],
  .comb 2037 [(1927,[tP 1 m0]),(629,[tP 1 (m1 0 2)])],
  .comb 2038 [(1800,[tP 1 m0]),(629,[tN 0 (m2 1 1 2 1)])],
  .comb 2039 [(1590,[tP 1 m0]),(629,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 2040 [(1898,[tP 1 m0]),(629,[tP 1 (m2 0 1 2 1)])],
  .comb 2041 [(864,[tP 1 m0]),(629,[tN 0 (m1 1 1)])],
  .divGuard 2042 2041 3,
  .comb 2043 [(865,[tP 1 m0]),(629,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 2044 [(866,[tP 1 m0]),(629,[tP 1 (m2 0 1 3 1)])],
  .comb 2045 [(1936,[tP 1 m0]),(629,[tP 1 (m1 0 1)])],
  .comb 2046 [(891,[tP 1 m0]),(629,[tP 1 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2047 [(1741,[tP 1 m0]),(629,[tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1),tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 2048 [(1668,[tP 1 m0]),(629,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2049 [(1868,[tP 1 m0]),(645,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2050 [(1869,[tP 1 m0]),(645,[tP 1 (m2 0 2 3 1)])],
  .comb 2051 [(921,[tP 1 m0]),(645,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 2052 [(1678,[tP 1 m0]),(645,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2053 [(1686,[tP 1 m0]),(645,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2054 [(1559,[tP 1 m0]),(645,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2055 [(1561,[tP 1 m0]),(645,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 2056 [(1954,[tP 1 m0]),(645,[tP 1 (m2 0 1 3 1)])],
  .comb 2057 [(352,[tP 1 m0]),(645,[tN 0 (m2 0 2 2 2)])],
  .comb 2058 [(1986,[tP 1 m0]),(645,[tN 0 (m1 2 2)])],
  .comb 2059 [(356,[tP 1 m0]),(645,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 2060 [(965,[tP 1 m0]),(645,[tP 1 (m2 0 1 2 1)])],
  .comb 2061 [(1225,[tP 1 m0]),(645,[tP 1 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 2062 [(2023,[tP 1 m0]),(645,[tP 1 (m2 0 1 3 1)])],
  .comb 2063 [(1886,[tP 1 m0]),(645,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 2064 [(1991,[tP 1 m0]),(645,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2065 [(1992,[tP 1 m0]),(645,[tN 0 (m2 2 1 3 1)])],
  .comb 2066 [(971,[tP 1 m0]),(645,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2067 [(1889,[tP 1 m0]),(645,[tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 2068 [(2027,[tP 1 m0]),(645,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2069 [(1890,[tP 1 m0]),(645,[tP 2 (m3 0 2 1 2 3 1),tP 2 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2070 [(981,[tP 1 m0]),(645,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2071 [(812,[tP 1 m0]),(645,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 2072 [(982,[tP 1 m0]),(645,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2073 [(1365,[tP 1 m0]),(645,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2074 [(1861,[tP 1 m0]),(645,[tP 1 (m2 2 1 3 1)])],
  .comb 2075 [(1928,[tP 1 m0]),(645,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 2076 [(1531,[tP 1 m0]),(645,[tN 0 (m2 1 1 3 1)])],
  .comb 2077 [(873,[tP 1 m0]),(645,[tN 0 (m2 1 1 2 1)])],
  .comb 2078 [(880,[tP 1 m0]),(645,[tP 1 (m2 0 1 1 1)])],
  .comb 2079 [(2006,[tP 1 m0]),(645,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 2080 [(1664,[tP 1 m0]),(645,[tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2)])],
  .comb 2081 [(885,[tP 1 m0]),(645,[tP 1 (m2 0 1 1 1),tN 0 (m2 0 1 2 1)])],
  .comb 2082 [(1900,[tP 1 m0]),(645,[tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 1 1 3 2)])],
  .comb 2083 [(1901,[tP 1 m0]),(645,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 2084 [(2008,[tP 1 m0]),(643,[tP 1 (m2 1 1 3 1)])],
  .comb 2085 [(2009,[tP 1 m0]),(643,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2086 [(922,[tP 1 m0]),(643,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2087 [(1679,[tP 1 m0]),(643,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 2088 [(1618,[tP 1 m0]),(643,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2089 [(1194,[tP 1 m0]),(643,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 2090 [(1687,[tP 1 m0]),(643,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2091 [(1621,[tP 1 m0]),(643,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 2092 [(2014,[tP 1 m0]),(643,[tN 0 (m1 3 2)])],
  .comb 2093 [(1211,[tP 1 m0]),(643,[tN 0 (m2 0 2 1 1)])],
  .comb 2094 [(1987,[tP 1 m0]),(643,[tN 0 (m1 2 2)])],
  .comb 2095 [(2059,[tP 1 m0]),(643,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 2096 [(964,[tP 1 m0]),(643,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2097 [(1221,[tP 1 m0]),(643,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])],
  .comb 2098 [(2060,[tP 1 m0]),(643,[tP 1 (m2 0 1 2 1)])],
  .comb 2099 [(2022,[tP 1 m0]),(643,[tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 2100 [(2062,[tP 1 m0]),(643,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2101 [(2063,[tP 1 m0]),(643,[tN 0 (m2 0 1 3 1)])],
  .comb 2102 [(1993,[tP 1 m0]),(643,[tP 1 (m2 1 1 3 1)])],
  .comb 2103 [(2026,[tP 1 m0]),(643,[tP 2 (m3 1 2 2 2 3 1),tP 2 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 2104 [(2068,[tP 1 m0]),(643,[tN 1 (m4 0 2 1 1 2 1 3 1),tN 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2105 [(2069,[tP 1 m0]),(643,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2106 [(2071,[tP 1 m0]),(643,[tN 0 m0])],
  .comb 2107 [(2031,[tP 1 m0]),(643,[tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 2108 [(983,[tP 1 m0]),(643,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 2109 [(984,[tP 1 m0]),(643,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 2110 [(2032,[tP 1 m0]),(643,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])],
  .comb 2111 [(1997,[tP 1 m0]),(643,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 2112 [(985,[tP 1 m0]),(643,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2113 [(1829,[tP 1 m0]),(643,[tP 1 (m2 1 1 3 1)])],
  .comb 2114 [(1768,[tP 1 m0]),(643,[tN 0 (m2 0 1 3 1)])],
  .comb 2115 [(1527,[tP 1 m0]),(643,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 2116 [(989,[tP 1 m0]),(643,[tN 0 (m2 0 2 2 1)])],
  .comb 2117 [(1003,[tP 1 m0]),(643,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2118 [(874,[tP 1 m0]),(643,[tP 1 (m2 1 1 2 1)])],
  .comb 2119 [(878,[tP 1 m0]),(643,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 2120 [(1602,[tP 1 m0]),(643,[tP 1 (m3 0 3 1 1 3 1),tP 1 (m3 0 2 1 2 3 1)])],
  .comb 2121 [(2047,[tP 1 m0]),(643,[tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1),tN 0 (m2 2 1 3 2)])],
  .comb 2122 [(2048,[tP 1 m0]),(643,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2123 [(1835,[tN 0 m0]),(623,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 2124 [(1836,[tN 0 m0]),(623,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2125 [(1837,[tN 0 m0]),(623,[tN 0 (m2 0 1 2 1)])],
  .comb 2126 [(912,[tN 0 m0]),(623,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2127 [(932,[tN 0 m0]),(623,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 2128 [(1192,[tN 0 m0]),(623,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2129 [(1554,[tN 0 m0]),(623,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2130 [(1489,[tN 0 m0]),(623,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2131 [(1198,[tN 0 m0]),(623,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 2132 [(1555,[tN 0 m0]),(623,[tP 1 (m2 1 1 3 2)])],
  .comb 2133 [(1750,[tN 0 m0]),(623,[tN 0 (m1 3 2)])],
  .comb 2134 [(1490,[tN 0 m0]),(623,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2135 [(1876,[tN 0 m0]),(623,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 2136 [(2092,[tN 0 m0]),(623,[tN 0 (m2 1 1 3 1)])],
  .comb 2137 [(1216,[tN 0 m0]),(623,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 2138 [(1958,[tN 0 m0]),(623,[tP 1 (m2 1 1 3 1)])],
  .comb 2139 [(1848,[tN 0 m0]),(623,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 2140 [(1885,[tN 0 m0]),(623,[tN 0 (m2 1 3 2 1),tN 0 (m2 1 2 2 2)])],
  .comb 2141 [(2064,[tN 0 m0]),(623,[tP 1 (m2 1 1 2 1)])],
  .comb 2142 [(2067,[tN 0 m0]),(623,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2143 [(974,[tN 0 m0]),(623,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 2144 [(1760,[tN 0 m0]),(623,[tP 1 (m1 2 2),tP 1 (m2 2 1 3 1)])],
  .comb 2145 [(1852,[tN 0 m0]),(623,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2146 [(1853,[tN 0 m0]),(623,[tN 0 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2147 [(1854,[tN 0 m0]),(623,[tN 1 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 2148 [(1891,[tN 0 m0]),(623,[tN 1 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2),tN 0 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2149 [(1354,[tN 0 m0]),(623,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 1 2 2 1 3 2)])],
  .comb 2150 [(1893,[tN 0 m0]),(623,[tP 1 (m1 2 1)])],
  .comb 2151 [(1366,[tN 0 m0]),(623,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 2152 [(852,[tN 0 m0]),(623,[tP 1 (m2 0 1 3 1)])],
  .comb 2153 [(855,[tN 0 m0]),(623,[tP 1 (m2 0 1 2 1)])],
  .comb 2154 [(1651,[tN 0 m0]),(623,[tN 0 (m2 0 1 1 1)])],
  .comb 2155 [(1971,[tN 0 m0]),(623,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 2156 [(1999,[tN 0 m0]),(623,[tN 0 (m2 1 1 2 1)])],
  .comb 2157 [(1769,[tN 0 m0]),(623,[tP 1 (m2 2 1 3 2)])],
  .comb 2158 [(993,[tN 0 m0]),(623,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2159 [(995,[tN 0 m0]),(623,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 2160 [(1736,[tN 0 m0]),(623,[tN 0 (m2 2 3 3 2),tN 0 (m2 2 2 3 3)])],
  .comb 2161 [(1867,[tN 0 m0]),(623,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2162 [(627,[tN 0 m0]),(625,[tN 0 m0])],
  .comb 2163 [(661,[tN 0 m0]),(625,[tN 0 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 2164 [(678,[tN 0 m0]),(625,[tN 0 (m1 2 3),tP 2 (m2 2 2 3 1)])],
  .comb 2165 [(683,[tN 0 m0]),(625,[tN 0 (m2 2 1 3 2),tN 1 (m1 3 3)])],
  .comb 2166 [(690,[tN 0 m0]),(625,[tN 1 (m1 2 3),tP 1 (m2 2 2 3 1),tP 1 (m2 2 1 3 2)])],
  .comb 2167 [(695,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 2168 [(698,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 1 2 3),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2169 [(731,[tN 0 m0]),(625,[tN 0 (m3 1 1 2 1 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 2170 [(734,[tN 0 m0]),(625,[tP 1 (m2 1 1 2 3),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2171 [(752,[tN 0 m0]),(625,[tN 0 (m3 0 1 2 1 3 2),tN 0 (m2 0 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 2172 [(755,[tN 0 m0]),(625,[tP 1 (m2 0 1 2 3),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2173 [(1502,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 2174 [(1856,[tN 0 m0]),(625,[tP 1 (m2 1 1 2 1)])],
  .comb 2175 [(2150,[tN 0 m0]),(625,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 2176 [(1576,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2177 [(1513,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2178 [(1825,[tN 0 m0]),(625,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2179 [(1826,[tN 0 m0]),(625,[tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 2180 [(1795,[tN 0 m0]),(625,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2181 [(1796,[tN 0 m0]),(625,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2182 [(1764,[tN 0 m0]),(625,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2183 [(1765,[tN 0 m0]),(625,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 2184 [(1895,[tN 0 m0]),(625,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2185 [(2039,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2186 [(1863,[tN 0 m0]),(625,[tN 0 (m2 1 1 3 1)])],
  .comb 2187 [(2157,[tN 0 m0]),(625,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 2188 [(2115,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2189 [(1865,[tN 0 m0]),(625,[tN 0 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2),tN 0 (m2 2 2 3 1),tP 1 (m2 2 1 3 2)])],
  .comb 2190 [(897,[tN 0 m0]),(625,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2191 [(900,[tN 0 m0]),(625,[tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 2192 [(902,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 2193 [(910,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 1 1 3 2),tN 0 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2)])],
  .comb 2194 [(1804,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2195 [(1745,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 2196 [(1774,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2197 [(1870,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2198 [(1806,[tN 0 m0]),(625,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2199 [(1747,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 2200 [(1775,[tN 0 m0]),(625,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2201 [(1871,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2202 [(1807,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2203 [(1748,[tN 0 m0]),(625,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk3 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step3_ok : checkStepChunk bank (deg3Guards 0) stepChunk3 = true := by
  unfold stepChunk3 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
