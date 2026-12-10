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
  .comb 1843 [(1333,[tN 0 m0]),(652,[tN 0 (m2 0 1 1 1)])],
  .comb 1844 [(1013,[tN 0 m0]),(652,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 1845 [(1014,[tN 0 m0]),(652,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 1846 [(1692,[tN 0 m0]),(652,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 2 (m3 0 1 2 2 3 2),tP 2 (m3 0 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 1847 [(1568,[tN 0 m0]),(652,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1848 [(822,[tN 0 m0]),(652,[tN 0 m0])],
  .comb 1849 [(1424,[tN 0 m0]),(652,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1850 [(857,[tN 0 m0]),(652,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 1851 [(1038,[tN 0 m0]),(652,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1852 [(879,[tN 0 m0]),(652,[tP 1 (m2 2 1 3 1)])],
  .comb 1853 [(883,[tN 0 m0]),(652,[tP 1 (m2 1 1 3 1)])],
  .comb 1854 [(1774,[tN 0 m0]),(652,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 1855 [(1778,[tN 0 m0]),(652,[tP 1 (m2 0 1 2 1)])],
  .comb 1856 [(1049,[tN 0 m0]),(652,[tN 0 (m2 1 2 3 1)])],
  .comb 1857 [(1782,[tN 0 m0]),(652,[tP 1 (m2 0 1 1 1)])],
  .comb 1858 [(1053,[tN 0 m0]),(652,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 1859 [(1121,[tN 0 m0]),(652,[tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])],
  .comb 1860 [(1727,[tN 0 m0]),(652,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1),tN 0 (m2 0 1 3 2)])],
  .comb 1861 [(1668,[tN 0 m0]),(652,[tN 0 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2)])],
  .comb 1862 [(1669,[tN 0 m0]),(654,[tP 1 (m2 0 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 1863 [(945,[tN 0 m0]),(654,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1864 [(1542,[tN 0 m0]),(654,[tP 1 (m2 0 1 1 2)])],
  .comb 1865 [(1543,[tN 0 m0]),(654,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1866 [(1674,[tN 0 m0]),(654,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 1867 [(354,[tN 0 m0]),(654,[tP 1 (m3 0 1 1 2 3 2)])],
  .comb 1868 [(361,[tN 0 m0]),(654,[tN 0 (m2 1 2 3 2)])],
  .comb 1869 [(1266,[tN 0 m0]),(654,[tN 0 (m1 3 2)])],
  .comb 1870 [(1836,[tN 0 m0]),(654,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 1871 [(985,[tN 0 m0]),(654,[tN 0 (m2 0 1 3 1)])],
  .comb 1872 [(1553,[tN 0 m0]),(654,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1873 [(1837,[tN 0 m0]),(654,[tN 0 (m2 1 2 3 1)])],
  .comb 1874 [(1286,[tN 0 m0]),(654,[tP 1 (m3 1 2 2 1 3 2),tP 1 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 1875 [(1002,[tN 0 m0]),(654,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1876 [(1314,[tN 0 m0]),(654,[tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 1877 [(1814,[tN 0 m0]),(654,[tN 0 (m2 0 1 3 1)])],
  .comb 1878 [(1842,[tN 0 m0]),(654,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 1879 [(1843,[tN 0 m0]),(654,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])],
  .comb 1880 [(1011,[tN 0 m0]),(654,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1881 [(1012,[tN 0 m0]),(654,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 1882 [(1628,[tN 0 m0]),(654,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 1883 [(1848,[tN 0 m0]),(654,[tN 0 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 1884 [(1573,[tN 0 m0]),(654,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1)])],
  .comb 1885 [(1421,[tN 0 m0]),(654,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1886 [(1037,[tN 0 m0]),(654,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 1887 [(878,[tN 0 m0]),(654,[tP 1 (m2 2 1 3 1)])],
  .comb 1888 [(886,[tN 0 m0]),(654,[tP 1 (m2 1 1 2 1)])],
  .comb 1889 [(1775,[tN 0 m0]),(654,[tN 0 (m2 0 1 2 1)])],
  .comb 1890 [(1822,[tN 0 m0]),(654,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 1891 [(1780,[tN 0 m0]),(654,[tN 0 (m2 0 1 1 1)])],
  .comb 1892 [(894,[tN 0 m0]),(654,[tP 1 (m1 3 1)])],
  .comb 1893 [(1794,[tN 0 m0]),(654,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 1894 [(924,[tN 0 m0]),(654,[tP 1 (m2 1 1 2 1),tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 1895 [(1606,[tN 0 m0]),(654,[tN 0 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2)])],
  .comb 1896 [(1608,[tP 1 m0]),(656,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1897 [(1541,[tP 1 m0]),(656,[tN 0 (m2 0 1 2 1)])],
  .comb 1898 [(943,[tP 1 m0]),(656,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 1899 [(955,[tP 1 m0]),(656,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1900 [(1614,[tP 1 m0]),(656,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1901 [(1259,[tP 1 m0]),(656,[tP 1 (m2 2 1 3 2)])],
  .comb 1902 [(1550,[tP 1 m0]),(656,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 1903 [(1869,[tP 1 m0]),(656,[tP 1 (m1 3 2)])],
  .comb 1904 [(1835,[tP 1 m0]),(656,[tN 0 (m2 2 1 3 1)])],
  .comb 1905 [(1278,[tP 1 m0]),(656,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 1906 [(1876,[tP 1 m0]),(656,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 1907 [(1877,[tP 1 m0]),(656,[tN 0 (m3 0 1 2 2 3 1),tN 0 (m3 0 1 2 1 3 2)])],
  .comb 1908 [(1840,[tP 1 m0]),(656,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 1909 [(1841,[tP 1 m0]),(656,[tN 0 (m2 0 1 2 1)])],
  .comb 1910 [(1846,[tP 1 m0]),(656,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 1911 [(1882,[tP 1 m0]),(656,[tN 0 (m3 0 2 2 2 3 1),tN 1 (m4 0 1 1 1 2 2 3 1),tN 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 1912 [(1847,[tP 1 m0]),(656,[tN 0 (m3 0 2 1 2 2 1),tN 1 (m3 0 1 1 3 2 1),tN 1 (m3 0 1 1 2 2 2)])],
  .comb 1913 [(1819,[tP 1 m0]),(656,[tN 0 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2)])],
  .comb 1914 [(1575,[tP 1 m0]),(656,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 1915 [(1850,[tP 1 m0]),(656,[tP 1 (m1 2 1)])],
  .comb 1916 [(880,[tP 1 m0]),(656,[tN 0 (m2 1 1 3 1)])],
  .comb 1917 [(882,[tP 1 m0]),(656,[tP 1 (m1 2 1)])],
  .divGuard 1918 1917 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 1919 [(885,[tP 1 m0]),(656,[tN 0 (m2 1 1 2 1)])],
  .comb 1920 [(1776,[tP 1 m0]),(656,[tP 1 (m2 0 1 1 1)])],
  .comb 1921 [(1781,[tP 1 m0]),(656,[tP 1 (m2 0 1 2 1)])],
  .comb 1922 [(1783,[tP 1 m0]),(656,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 1923 [(1892,[tP 1 m0]),(656,[tP 1 (m2 2 1 3 2)])],
  .comb 1924 [(1603,[tP 1 m0]),(656,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1925 [(1729,[tN 0 m0]),(658,[tP 1 (m2 1 1 2 2)])],
  .comb 1926 [(1610,[tN 0 m0]),(658,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 1927 [(950,[tN 0 m0]),(658,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 1928 [(1733,[tN 0 m0]),(658,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 1929 [(967,[tN 0 m0]),(658,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1930 [(358,[tN 0 m0]),(658,[tP 1 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 1931 [(976,[tN 0 m0]),(658,[tP 1 (m2 0 1 3 1)])],
  .comb 1932 [(370,[tN 0 m0]),(658,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 1933 [(1618,[tN 0 m0]),(658,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1934 [(1270,[tN 0 m0]),(658,[tP 1 (m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 1935 [(1871,[tN 0 m0]),(658,[tP 1 (m2 1 1 3 1)])],
  .comb 1936 [(989,[tN 0 m0]),(658,[tP 1 (m2 0 1 2 1)])],
  .comb 1937 [(1807,[tN 0 m0]),(658,[tP 1 (m2 0 2 3 1)])],
  .comb 1938 [(1811,[tN 0 m0]),(658,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 1939 [(1281,[tN 0 m0]),(658,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 1940 [(1003,[tN 0 m0]),(658,[tP 1 (m2 0 1 2 2)])],
  .comb 1941 [(1004,[tN 0 m0]),(658,[tP 1 (m2 0 1 2 2)])],
  .comb 1942 [(1908,[tN 0 m0]),(658,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 1943 [(1815,[tN 0 m0]),(658,[tN 0 (m2 0 2 1 2),tN 0 (m2 0 1 1 3)])],
  .comb 1944 [(1816,[tN 0 m0]),(658,[tP 1 (m2 0 1 1 1)])],
  .comb 1945 [(1330,[tN 0 m0]),(658,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 1946 [(1753,[tN 0 m0]),(658,[tN 0 (m3 1 2 2 1 3 2),tN 1 (m3 1 1 2 2 3 2),tN 1 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 1947 [(1019,[tN 0 m0]),(658,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 1948 [(798,[tN 0 m0]),(658,[tN 0 m0])],
  .comb 1949 [(1629,[tN 0 m0]),(658,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 1 1 3 2 1)])],
  .comb 1950 [(1914,[tN 0 m0]),(658,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 1951 [(1425,[tN 0 m0]),(658,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 1952 [(859,[tN 0 m0]),(658,[tP 1 (m1 2 1)])],
  .comb 1953 [(890,[tN 0 m0]),(658,[tP 1 (m2 2 1 3 1)])],
  .comb 1954 [(1855,[tN 0 m0]),(658,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 1955 [(891,[tN 0 m0]),(658,[tP 1 (m2 0 1 3 1)])],
  .comb 1956 [(1711,[tN 0 m0]),(658,[tN 0 (m2 0 1 1 1)])],
  .comb 1957 [(1057,[tN 0 m0]),(658,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1958 [(1825,[tN 0 m0]),(658,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 1959 [(1798,[tN 0 m0]),(658,[tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])],
  .comb 1960 [(1667,[tN 0 m0]),(658,[tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2)])],
  .comb 1961 [(1800,[tP 1 m0]),(670,[tP 1 (m2 1 1 3 2)])],
  .comb 1962 [(948,[tP 1 m0]),(670,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 1963 [(1802,[tP 1 m0]),(670,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 1964 [(1732,[tP 1 m0]),(670,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 1965 [(355,[tP 1 m0]),(670,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 1966 [(1742,[tP 1 m0]),(670,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 1967 [(983,[tP 1 m0]),(670,[tP 1 (m2 0 1 3 1)])],
  .comb 1968 [(380,[tP 1 m0]),(670,[tP 1 (m2 0 2 3 2)])],
  .comb 1969 [(384,[tP 1 m0]),(670,[tP 1 (m2 2 1 3 2)])],
  .comb 1970 [(1556,[tP 1 m0]),(670,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 1971 [(390,[tP 1 m0]),(670,[tP 1 (m2 0 2 3 1)])],
  .comb 1972 [(1558,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 1973 [(1810,[tP 1 m0]),(670,[tP 1 (m2 0 1 2 1)])],
  .comb 1974 [(996,[tP 1 m0]),(670,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 1975 [(1288,[tP 1 m0]),(670,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 1976 [(1813,[tP 1 m0]),(670,[tP 1 (m2 2 3 3 1),tP 1 (m2 2 2 3 2)])],
  .comb 1977 [(1906,[tP 1 m0]),(670,[tP 1 (m2 2 1 3 1)])],
  .comb 1978 [(1321,[tP 1 m0]),(670,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 1979 [(1006,[tP 1 m0]),(670,[tP 1 (m2 0 2 3 1)])],
  .comb 1980 [(1944,[tP 1 m0]),(670,[tP 1 (m3 0 2 1 1 2 1),tP 1 (m3 0 1 1 2 2 1)])],
  .comb 1981 [(1021,[tP 1 m0]),(670,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1982 [(1023,[tP 1 m0]),(670,[tN 0 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 1983 [(816,[tP 1 m0]),(670,[tP 1 m0])],
  .comb 1984 [(828,[tP 1 m0]),(670,[tN 0 (m1 2 2),tN 0 (m2 2 1 3 1)])],
  .comb 1985 [(1027,[tP 1 m0]),(670,[tN 0 (m1 1 1)])],
  .comb 1986 [(834,[tP 1 m0]),(670,[tP 1 (m2 0 1 1 1),tP 1 (m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 1987 [(837,[tP 1 m0]),(670,[tP 1 m0])],
  .comb 1988 [(1029,[tP 1 m0]),(670,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1989 [(1030,[tP 1 m0]),(670,[tN 0 (m2 0 1 2 2)])],
  .comb 1990 [(1031,[tP 1 m0]),(670,[tP 1 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 1991 [(1032,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1992 [(1033,[tP 1 m0]),(670,[tP 1 (m1 1 1)])],
  .comb 1993 [(1696,[tP 1 m0]),(670,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 1994 [(1422,[tP 1 m0]),(670,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 1995 [(1039,[tP 1 m0]),(670,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 1996 [(1040,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 1997 [(1044,[tP 1 m0]),(670,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 1998 [(1045,[tP 1 m0]),(670,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 1999 [(1646,[tP 1 m0]),(670,[tP 1 (m2 0 1 2 1)])],
  .comb 2000 [(1922,[tP 1 m0]),(670,[tN 0 (m2 2 1 3 1)])],
  .comb 2001 [(897,[tP 1 m0]),(670,[tP 1 (m2 1 1 3 1)])],
  .comb 2002 [(1656,[tP 1 m0]),(670,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 2003 [(1059,[tP 1 m0]),(670,[tP 1 (m2 1 2 3 1)])],
  .comb 2004 [(1061,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2005 [(903,[tP 1 m0]),(670,[tN 0 (m2 2 1 3 2)])],
  .comb 2006 [(1065,[tP 1 m0]),(670,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 2007 [(907,[tP 1 m0]),(670,[tN 0 (m2 0 2 1 1)])],
  .comb 2008 [(1724,[tP 1 m0]),(670,[tP 1 (m3 0 2 2 1 3 2),tP 1 (m2 0 2 3 3)])],
  .comb 2009 [(1826,[tP 1 m0]),(670,[tP 1 (m2 1 2 2 1),tP 1 (m2 1 1 2 2),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2010 [(154,[tP 1 m0]),(670,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 2011 [(155,[tP 1 m0]),(670,[tN 0 (m2 1 1 3 2)])],
  .comb 2012 [(156,[tP 1 m0]),(670,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2013 [(157,[tP 1 m0]),(670,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2014 [(158,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 2015 [(159,[tP 1 m0]),(670,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2016 [(934,[tP 1 m0]),(670,[tN 0 (m1 1 2)])],
  .comb 2017 [(935,[tP 1 m0]),(670,[tP 1 (m1 0 2)])],
  .comb 2018 [(1174,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 2019 [(1201,[tP 1 m0]),(670,[tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2020 [(1827,[tP 1 m0]),(670,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1),tN 0 (m2 1 1 2 2)])],
  .comb 2021 [(323,[tN 0 m0]),(672,[tP 1 (m2 0 1 1 2),tN 0 (m1 1 3)])],
  .comb 2022 [(1862,[tN 0 m0]),(672,[tN 0 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 2023 [(946,[tN 0 m0]),(672,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2024 [(1864,[tN 0 m0]),(672,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2025 [(1865,[tN 0 m0]),(672,[tP 1 (m2 1 2 2 1)])],
  .comb 2026 [(1675,[tN 0 m0]),(672,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 2027 [(353,[tN 0 m0]),(672,[tP 1 (m3 1 1 2 2 3 2)])],
  .comb 2028 [(1681,[tN 0 m0]),(672,[tP 1 (m2 2 2 3 2)])],
  .comb 2029 [(1967,[tN 0 m0]),(672,[tP 1 (m2 0 1 3 1)])],
  .comb 2030 [(379,[tN 0 m0]),(672,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 2031 [(1935,[tN 0 m0]),(672,[tN 0 (m2 1 1 3 1)])],
  .comb 2032 [(986,[tN 0 m0]),(672,[tN 0 (m2 0 1 3 1)])],
  .comb 2033 [(1554,[tN 0 m0]),(672,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2034 [(1969,[tN 0 m0]),(672,[tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 2035 [(1555,[tN 0 m0]),(672,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2036 [(1936,[tN 0 m0]),(672,[tN 0 (m2 0 1 2 1)])],
  .comb 2037 [(990,[tN 0 m0]),(672,[tP 1 (m2 0 1 1 1)])],
  .comb 2038 [(387,[tN 0 m0]),(672,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 2039 [(1282,[tN 0 m0]),(672,[tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2040 [(1976,[tN 0 m0]),(672,[tN 0 (m2 2 1 3 1)])],
  .comb 2041 [(1977,[tN 0 m0]),(672,[tN 0 (m2 2 3 3 1),tN 0 (m2 2 2 3 2)])],
  .comb 2042 [(1005,[tN 0 m0]),(672,[tN 0 (m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 2043 [(1319,[tN 0 m0]),(672,[tN 0 (m2 1 1 2 1)])],
  .comb 2044 [(1007,[tN 0 m0]),(672,[tN 0 (m2 1 2 3 1)])],
  .comb 2045 [(1879,[tN 0 m0]),(672,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2046 [(1020,[tN 0 m0]),(672,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 2047 [(1022,[tN 0 m0]),(672,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2048 [(1983,[tN 0 m0]),(672,[tN 0 (m1 2 2),tN 0 (m2 2 1 3 1)])],
  .comb 2049 [(1026,[tN 0 m0]),(672,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2050 [(1985,[tN 0 m0]),(672,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 2051 [(825,[tN 0 m0]),(672,[tP 1 m0])],
  .comb 2052 [(1984,[tN 0 m0]),(672,[tP 1 m0])],
  .comb 2053 [(1028,[tN 0 m0]),(672,[tN 0 (m1 0 1)])],
  .comb 2054 [(1988,[tN 0 m0]),(672,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 2055 [(1989,[tN 0 m0]),(672,[tP 1 (m1 0 1)])],
  .comb 2056 [(1884,[tN 0 m0]),(672,[tP 2 (m3 0 3 1 1 2 1),tP 2 (m3 0 2 1 2 2 1),tP 1 (m3 0 2 1 1 2 2)])],
  .comb 2057 [(1764,[tN 0 m0]),(672,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2058 [(1419,[tN 0 m0]),(672,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 2059 [(861,[tN 0 m0]),(672,[tN 0 (m1 1 1)])],
  .comb 2060 [(862,[tN 0 m0]),(672,[tN 0 (m2 0 1 1 1)])],
  .comb 2061 [(1041,[tN 0 m0]),(672,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2062 [(266,[tN 0 m0]),(672,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 2063 [(267,[tN 0 m0]),(672,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2064 [(1046,[tN 0 m0]),(672,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2065 [(1647,[tN 0 m0]),(672,[tN 0 (m2 1 1 2 1)])],
  .comb 2066 [(1712,[tN 0 m0]),(672,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 2067 [(2005,[tN 0 m0]),(672,[tP 1 (m1 3 1)])],
  .comb 2068 [(919,[tN 0 m0]),(672,[tP 1 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2069 [(921,[tN 0 m0]),(672,[tP 1 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])],
  .comb 2070 [(929,[tN 0 m0]),(672,[tP 1 (m2 1 1 3 1),tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 2071 [(153,[tN 0 m0]),(672,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2072 [(2010,[tN 0 m0]),(672,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2073 [(2011,[tN 0 m0]),(672,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2074 [(2012,[tN 0 m0]),(672,[tP 1 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 2075 [(2013,[tN 0 m0]),(672,[tN 0 (m2 0 1 3 2)])],
  .comb 2076 [(1178,[tN 0 m0]),(672,[tN 0 (m2 0 2 3 1),tN 0 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2077 [(1895,[tN 0 m0]),(672,[tP 1 (m2 0 2 2 1),tP 1 (m3 0 1 1 1 2 1),tP 1 (m2 0 1 2 2)])],
  .comb 2078 [(1828,[tP 1 m0]),(686,[tP 1 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 2079 [(1829,[tP 1 m0]),(686,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2080 [(952,[tP 1 m0]),(686,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2081 [(1679,[tP 1 m0]),(686,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2082 [(1257,[tP 1 m0]),(686,[tN 0 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 2083 [(1682,[tP 1 m0]),(686,[tP 1 (m2 2 2 3 1)])],
  .comb 2084 [(1619,[tP 1 m0]),(686,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2085 [(1621,[tP 1 m0]),(686,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2086 [(1274,[tP 1 m0]),(686,[tP 1 (m2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 2087 [(1276,[tP 1 m0]),(686,[tN 0 (m1 2 2)])],
  .comb 2088 [(1838,[tP 1 m0]),(686,[tN 0 (m2 2 1 3 1)])],
  .comb 2089 [(1973,[tP 1 m0]),(686,[tP 1 (m2 0 1 3 1)])],
  .comb 2090 [(1277,[tP 1 m0]),(686,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 2091 [(997,[tP 1 m0]),(686,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2092 [(1284,[tP 1 m0]),(686,[tN 0 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 2093 [(2043,[tP 1 m0]),(686,[tP 1 (m2 1 1 3 1)])],
  .comb 2094 [(1945,[tP 1 m0]),(686,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 2095 [(1909,[tP 1 m0]),(686,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2096 [(1878,[tP 1 m0]),(686,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2097 [(1760,[tP 1 m0]),(686,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2098 [(1910,[tP 1 m0]),(686,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 2099 [(1034,[tP 1 m0]),(686,[tP 1 (m2 1 2 2 1)])],
  .comb 2100 [(1427,[tP 1 m0]),(686,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2101 [(863,[tP 1 m0]),(686,[tN 0 (m2 1 1 2 1)])],
  .comb 2102 [(864,[tP 1 m0]),(686,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 2103 [(1047,[tP 1 m0]),(686,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2104 [(2065,[tP 1 m0]),(686,[tP 1 (m2 1 1 3 1)])],
  .comb 2105 [(1714,[tP 1 m0]),(686,[tN 0 (m2 2 1 3 1)])],
  .comb 2106 [(1595,[tP 1 m0]),(686,[tN 0 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 2107 [(913,[tP 1 m0]),(686,[tP 1 (m1 1 1)])],
  .divGuard 2108 2107 0,
  .comb 2109 [(914,[tP 1 m0]),(686,[tP 1 (m2 0 1 2 1)])],
  .comb 2110 [(916,[tP 1 m0]),(686,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 2111 [(1795,[tP 1 m0]),(686,[tP 1 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 2112 [(918,[tP 1 m0]),(686,[tN 0 (m2 1 1 2 2)])],
  .comb 2113 [(926,[tP 1 m0]),(686,[tP 1 (m2 1 1 2 1),tN 0 (m1 2 2)])],
  .comb 2114 [(1860,[tP 1 m0]),(686,[tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 2115 [(936,[tP 1 m0]),(686,[tP 1 (m2 1 1 2 1)])],
  .comb 2116 [(1861,[tP 1 m0]),(686,[tP 1 (m2 0 2 3 1),tP 1 (m3 0 1 1 1 3 1),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2117 [(2021,[tP 1 m0]),(668,[tN 0 (m3 0 1 1 1 2 1),tP 1 (m2 1 2 2 1)])],
  .comb 2118 [(1730,[tP 1 m0]),(668,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 2119 [(1671,[tP 1 m0]),(668,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2120 [(951,[tP 1 m0]),(668,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2121 [(1734,[tP 1 m0]),(668,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2122 [(1678,[tP 1 m0]),(668,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 2123 [(977,[tP 1 m0]),(668,[tP 1 (m2 0 1 3 1)])],
  .comb 2124 [(980,[tP 1 m0]),(668,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2125 [(1271,[tP 1 m0]),(668,[tN 0 (m1 3 2)])],
  .comb 2126 [(2032,[tP 1 m0]),(668,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 2127 [(1273,[tP 1 m0]),(668,[tN 0 (m2 0 2 1 1)])],
  .comb 2128 [(2038,[tP 1 m0]),(668,[tN 0 (m2 2 2 3 1)])],
  .comb 2129 [(2037,[tP 1 m0]),(668,[tN 0 (m2 0 1 2 1)])],
  .comb 2130 [(1971,[tP 1 m0]),(668,[tP 1 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 2131 [(1974,[tP 1 m0]),(668,[tN 0 (m2 0 1 1 1)])],
  .comb 2132 [(1283,[tP 1 m0]),(668,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])],
  .comb 2133 [(2093,[tP 1 m0]),(668,[tN 0 (m2 1 2 2 2),tN 0 (m2 1 1 2 3)])],
  .comb 2134 [(1978,[tP 1 m0]),(668,[tN 0 (m3 0 2 1 1 2 1),tN 0 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 2135 [(1980,[tP 1 m0]),(668,[tN 0 (m2 0 1 2 1)])],
  .comb 2136 [(1008,[tP 1 m0]),(668,[tP 1 (m2 0 1 1 2)])],
  .comb 2137 [(1009,[tP 1 m0]),(668,[tP 1 (m2 0 1 1 2)])],
  .comb 2138 [(2045,[tP 1 m0]),(668,[tP 1 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 2139 [(2097,[tP 1 m0]),(668,[tP 1 (m3 1 2 2 2 3 1),tP 1 (m3 1 1 2 3 3 1)])],
  .comb 2140 [(1694,[tP 1 m0]),(668,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2141 [(1024,[tP 1 m0]),(668,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 2142 [(1025,[tP 1 m0]),(668,[tP 1 (m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 2143 [(2051,[tP 1 m0]),(668,[tP 1 (m2 1 1 2 1),tP 1 (m1 2 2)])],
  .comb 2144 [(2049,[tP 1 m0]),(668,[tN 0 (m1 3 1)])],
  .comb 2145 [(2056,[tP 1 m0]),(668,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2146 [(1986,[tP 1 m0]),(668,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 2147 [(1987,[tP 1 m0]),(668,[tN 0 (m2 0 1 1 1),tN 0 (m1 1 2)])],
  .comb 2148 [(2053,[tP 1 m0]),(668,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2149 [(1990,[tP 1 m0]),(668,[tN 0 (m1 3 1)])],
  .comb 2150 [(1991,[tP 1 m0]),(668,[tP 1 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 2151 [(1992,[tP 1 m0]),(668,[tN 0 (m2 0 1 1 2)])],
  .comb 2152 [(2057,[tP 1 m0]),(668,[tN 0 (m3 1 2 2 2 3 1),tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 3 3 1),tN 1 (m3 1 1 2 2 3 2)])],
  .comb 2153 [(1993,[tP 1 m0]),(668,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 2 1 1 3 2),tP 1 (m4 0 1 1 2 2 1 3 1),tP 2 (m3 0 1 1 2 3 2)])],
  .comb 2154 [(1426,[tP 1 m0]),(668,[tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 2155 [(1431,[tP 1 m0]),(668,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2156 [(2059,[tP 1 m0]),(668,[tN 0 (m1 1 1)])],
  .comb 2157 [(2060,[tP 1 m0]),(668,[tN 0 (m2 0 1 1 1)])],
  .comb 2158 [(1042,[tP 1 m0]),(668,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 2159 [(1043,[tP 1 m0]),(668,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2160 [(2064,[tP 1 m0]),(668,[tP 1 (m1 3 1)])],
  .comb 2161 [(1857,[tP 1 m0]),(668,[tN 0 (m2 1 1 2 1)])],
  .comb 2162 [(1651,[tP 1 m0]),(668,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 2163 [(1051,[tP 1 m0]),(668,[tN 0 (m2 0 2 2 1)])],
  .comb 2164 [(1956,[tP 1 m0]),(668,[tP 1 (m2 0 1 2 1)])],
  .comb 2165 [(899,[tP 1 m0]),(668,[tN 0 (m1 1 1)])],
  .divGuard 2166 2165 3
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 2167 [(900,[tP 1 m0]),(668,[tP 1 (m2 1 1 3 1)])],
  .comb 2168 [(901,[tP 1 m0]),(668,[tP 1 (m2 0 1 3 1)])],
  .comb 2169 [(1063,[tP 1 m0]),(668,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2170 [(2007,[tP 1 m0]),(668,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 2171 [(931,[tP 1 m0]),(668,[tP 1 (m3 0 1 1 1 2 1),tN 0 (m2 1 2 2 1)])],
  .comb 2172 [(933,[tP 1 m0]),(668,[tP 1 (m2 0 2 2 1),tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2173 [(1797,[tP 1 m0]),(668,[tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1),tN 0 (m2 2 1 3 2)])],
  .comb 2174 [(2071,[tP 1 m0]),(668,[tP 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 2175 [(2014,[tP 1 m0]),(668,[tP 1 (m2 0 2 3 1)])],
  .comb 2176 [(2015,[tP 1 m0]),(668,[tN 0 (m2 1 2 3 1)])],
  .comb 2177 [(1726,[tP 1 m0]),(668,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2178 [(2016,[tP 1 m0]),(668,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 2179 [(2017,[tP 1 m0]),(668,[tN 0 (m2 0 1 1 1)])],
  .comb 2180 [(1925,[tP 1 m0]),(684,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2181 [(1926,[tP 1 m0]),(684,[tP 1 (m2 0 2 3 1)])],
  .comb 2182 [(953,[tP 1 m0]),(684,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 2183 [(1735,[tP 1 m0]),(684,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2184 [(357,[tP 1 m0]),(684,[tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2185 [(1743,[tP 1 m0]),(684,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2186 [(1620,[tP 1 m0]),(684,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 2187 [(1622,[tP 1 m0]),(684,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2188 [(2036,[tP 1 m0]),(684,[tP 1 (m2 0 1 3 1)])],
  .comb 2189 [(392,[tP 1 m0]),(684,[tN 0 (m2 0 2 2 2)])],
  .comb 2190 [(2087,[tP 1 m0]),(684,[tN 0 (m1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 2191 [(396,[tP 1 m0]),(684,[tN 0 (m2 0 2 2 1)])],
  .comb 2192 [(998,[tP 1 m0]),(684,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2193 [(1000,[tP 1 m0]),(684,[tP 1 (m2 0 1 2 1)])],
  .comb 2194 [(1001,[tP 1 m0]),(684,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 2195 [(1289,[tP 1 m0]),(684,[tP 1 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 2196 [(2134,[tP 1 m0]),(684,[tP 1 (m2 0 1 3 1)])],
  .comb 2197 [(1943,[tP 1 m0]),(684,[tP 1 (m3 0 2 1 1 3 1),tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2198 [(2094,[tP 1 m0]),(684,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 2199 [(2095,[tP 1 m0]),(684,[tN 0 (m2 2 1 3 1)])],
  .comb 2200 [(1010,[tP 1 m0]),(684,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2201 [(1946,[tP 1 m0]),(684,[tP 1 (m3 1 1 2 2 3 2),tP 1 (m3 1 1 2 1 3 3)])],
  .comb 2202 [(2140,[tP 1 m0]),(684,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 2203 [(1949,[tP 1 m0]),(684,[tP 2 (m3 0 2 1 2 3 1),tP 2 (m3 0 1 1 3 3 1),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2204 [(852,[tP 1 m0]),(684,[tP 1 m0])],
  .comb 2205 [(2099,[tP 1 m0]),(684,[tN 0 (m1 1 1)])],
  .comb 2206 [(1036,[tP 1 m0]),(684,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 2207 [(1429,[tP 1 m0]),(684,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2208 [(2102,[tP 1 m0]),(684,[tP 1 (m2 1 1 2 1)])],
  .comb 2209 [(865,[tP 1 m0]),(684,[tP 1 (m1 0 2)])],
  .comb 2210 [(1921,[tP 1 m0]),(684,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 2211 [(1999,[tP 1 m0]),(684,[tP 1 (m2 0 1 3 1)])],
  .comb 2212 [(1592,[tP 1 m0]),(684,[tN 0 (m2 1 1 3 1)])],
  .comb 2213 [(1067,[tP 1 m0]),(684,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 2214 [(908,[tP 1 m0]),(684,[tN 0 (m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 2215 [(910,[tP 1 m0]),(684,[tP 1 (m1 2 1)])],
  .comb 2216 [(1069,[tP 1 m0]),(684,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2217 [(917,[tP 1 m0]),(684,[tP 1 (m2 0 1 1 1)])],
  .comb 2218 [(2112,[tP 1 m0]),(684,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 2219 [(1723,[tP 1 m0]),(684,[tP 1 (m3 0 2 2 2 3 1),tP 1 (m3 0 2 2 1 3 2)])],
  .comb 2220 [(1959,[tP 1 m0]),(684,[tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 1 1 3 2)])],
  .comb 2221 [(2115,[tP 1 m0]),(684,[tN 0 (m1 2 2)])],
  .comb 2222 [(937,[tP 1 m0]),(684,[tP 1 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 2223 [(1960,[tP 1 m0]),(684,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2224 [(2118,[tP 1 m0]),(682,[tP 1 (m2 1 1 3 1)])],
  .comb 2225 [(2119,[tP 1 m0]),(682,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2226 [(954,[tP 1 m0]),(682,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 2227 [(1736,[tP 1 m0]),(682,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2228 [(1680,[tP 1 m0]),(682,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2229 [(1258,[tP 1 m0]),(682,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 2230 [(1744,[tP 1 m0]),(682,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 2231 [(2123,[tP 1 m0]),(682,[tP 1 (m2 0 1 3 1)])],
  .comb 2232 [(1683,[tP 1 m0]),(682,[tN 0 (m2 0 2 3 1)])],
  .comb 2233 [(2125,[tP 1 m0]),(682,[tN 0 (m1 3 2)])],
  .comb 2234 [(1275,[tP 1 m0]),(682,[tN 0 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 2235 [(2090,[tP 1 m0]),(682,[tN 0 (m1 2 2)])],
  .comb 2236 [(2191,[tP 1 m0]),(682,[tN 0 (m2 0 2 2 1)])],
  .comb 2237 [(999,[tP 1 m0]),(682,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2238 [(1285,[tP 1 m0]),(682,[tP 1 (m3 0 2 1 2 2 1),tP 1 (m3 0 1 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 2239 [(2193,[tP 1 m0]),(682,[tP 1 (m2 0 1 2 1)])],
  .comb 2240 [(2194,[tP 1 m0]),(682,[tP 1 (m2 0 1 1 1)])],
  .comb 2241 [(2133,[tP 1 m0]),(682,[tN 0 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2242 [(2196,[tP 1 m0]),(682,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk3 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step3_ok : checkStepChunk bank (deg3Guards 1) stepChunk3 = true := by
  unfold stepChunk3 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
