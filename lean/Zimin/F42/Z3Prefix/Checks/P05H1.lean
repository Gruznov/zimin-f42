import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P05H1`: IDs 1408 … 1535

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 5 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P05H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1408, by decide⟩,⟨1409, by decide⟩,⟨1410, by decide⟩,⟨1411, by decide⟩,⟨1412, by decide⟩,⟨1413, by decide⟩,⟨1414, by decide⟩,⟨1415, by decide⟩,⟨1416, by decide⟩,⟨1417, by decide⟩,⟨1418, by decide⟩,⟨1419, by decide⟩,⟨1420, by decide⟩,⟨1421, by decide⟩,⟨1422, by decide⟩,⟨1423, by decide⟩]
def part1 : List (Fin 77381) := [⟨1424, by decide⟩,⟨1425, by decide⟩,⟨1426, by decide⟩,⟨1427, by decide⟩,⟨1428, by decide⟩,⟨1429, by decide⟩,⟨1430, by decide⟩,⟨1431, by decide⟩,⟨1432, by decide⟩,⟨1433, by decide⟩,⟨1434, by decide⟩,⟨1435, by decide⟩,⟨1436, by decide⟩,⟨1437, by decide⟩,⟨1438, by decide⟩,⟨1439, by decide⟩]
def part2 : List (Fin 77381) := [⟨1440, by decide⟩,⟨1441, by decide⟩,⟨1442, by decide⟩,⟨1443, by decide⟩,⟨1444, by decide⟩,⟨1445, by decide⟩,⟨1446, by decide⟩,⟨1447, by decide⟩,⟨1448, by decide⟩,⟨1449, by decide⟩,⟨1450, by decide⟩,⟨1451, by decide⟩,⟨1452, by decide⟩,⟨1453, by decide⟩,⟨1454, by decide⟩,⟨1455, by decide⟩]
def part3 : List (Fin 77381) := [⟨1456, by decide⟩,⟨1457, by decide⟩,⟨1458, by decide⟩,⟨1459, by decide⟩,⟨1460, by decide⟩,⟨1461, by decide⟩,⟨1462, by decide⟩,⟨1463, by decide⟩,⟨1464, by decide⟩,⟨1465, by decide⟩,⟨1466, by decide⟩,⟨1467, by decide⟩,⟨1468, by decide⟩,⟨1469, by decide⟩,⟨1470, by decide⟩,⟨1471, by decide⟩]
def part4 : List (Fin 77381) := [⟨1472, by decide⟩,⟨1473, by decide⟩,⟨1474, by decide⟩,⟨1475, by decide⟩,⟨1476, by decide⟩,⟨1477, by decide⟩,⟨1478, by decide⟩,⟨1479, by decide⟩,⟨1480, by decide⟩,⟨1481, by decide⟩,⟨1482, by decide⟩,⟨1483, by decide⟩,⟨1484, by decide⟩,⟨1485, by decide⟩,⟨1486, by decide⟩,⟨1487, by decide⟩]
def part5 : List (Fin 77381) := [⟨1488, by decide⟩,⟨1489, by decide⟩,⟨1490, by decide⟩,⟨1491, by decide⟩,⟨1492, by decide⟩,⟨1493, by decide⟩,⟨1494, by decide⟩,⟨1495, by decide⟩,⟨1496, by decide⟩,⟨1497, by decide⟩,⟨1498, by decide⟩,⟨1499, by decide⟩,⟨1500, by decide⟩,⟨1501, by decide⟩,⟨1502, by decide⟩,⟨1503, by decide⟩]
def part6 : List (Fin 77381) := [⟨1504, by decide⟩,⟨1505, by decide⟩,⟨1506, by decide⟩,⟨1507, by decide⟩,⟨1508, by decide⟩,⟨1509, by decide⟩,⟨1510, by decide⟩,⟨1511, by decide⟩,⟨1512, by decide⟩,⟨1513, by decide⟩,⟨1514, by decide⟩,⟨1515, by decide⟩,⟨1516, by decide⟩,⟨1517, by decide⟩,⟨1518, by decide⟩,⟨1519, by decide⟩]
def part7 : List (Fin 77381) := [⟨1520, by decide⟩,⟨1521, by decide⟩,⟨1522, by decide⟩,⟨1523, by decide⟩,⟨1524, by decide⟩,⟨1525, by decide⟩,⟨1526, by decide⟩,⟨1527, by decide⟩,⟨1528, by decide⟩,⟨1529, by decide⟩,⟨1530, by decide⟩,⟨1531, by decide⟩,⟨1532, by decide⟩,⟨1533, by decide⟩,⟨1534, by decide⟩,⟨1535, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨5, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨5, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P05H1
