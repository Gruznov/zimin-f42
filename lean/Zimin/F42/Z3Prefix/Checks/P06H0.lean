import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P06H0`: IDs 1536 … 1663

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 6 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P06H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1536, by decide⟩,⟨1537, by decide⟩,⟨1538, by decide⟩,⟨1539, by decide⟩,⟨1540, by decide⟩,⟨1541, by decide⟩,⟨1542, by decide⟩,⟨1543, by decide⟩,⟨1544, by decide⟩,⟨1545, by decide⟩,⟨1546, by decide⟩,⟨1547, by decide⟩,⟨1548, by decide⟩,⟨1549, by decide⟩,⟨1550, by decide⟩,⟨1551, by decide⟩]
def part1 : List (Fin 77381) := [⟨1552, by decide⟩,⟨1553, by decide⟩,⟨1554, by decide⟩,⟨1555, by decide⟩,⟨1556, by decide⟩,⟨1557, by decide⟩,⟨1558, by decide⟩,⟨1559, by decide⟩,⟨1560, by decide⟩,⟨1561, by decide⟩,⟨1562, by decide⟩,⟨1563, by decide⟩,⟨1564, by decide⟩,⟨1565, by decide⟩,⟨1566, by decide⟩,⟨1567, by decide⟩]
def part2 : List (Fin 77381) := [⟨1568, by decide⟩,⟨1569, by decide⟩,⟨1570, by decide⟩,⟨1571, by decide⟩,⟨1572, by decide⟩,⟨1573, by decide⟩,⟨1574, by decide⟩,⟨1575, by decide⟩,⟨1576, by decide⟩,⟨1577, by decide⟩,⟨1578, by decide⟩,⟨1579, by decide⟩,⟨1580, by decide⟩,⟨1581, by decide⟩,⟨1582, by decide⟩,⟨1583, by decide⟩]
def part3 : List (Fin 77381) := [⟨1584, by decide⟩,⟨1585, by decide⟩,⟨1586, by decide⟩,⟨1587, by decide⟩,⟨1588, by decide⟩,⟨1589, by decide⟩,⟨1590, by decide⟩,⟨1591, by decide⟩,⟨1592, by decide⟩,⟨1593, by decide⟩,⟨1594, by decide⟩,⟨1595, by decide⟩,⟨1596, by decide⟩,⟨1597, by decide⟩,⟨1598, by decide⟩,⟨1599, by decide⟩]
def part4 : List (Fin 77381) := [⟨1600, by decide⟩,⟨1601, by decide⟩,⟨1602, by decide⟩,⟨1603, by decide⟩,⟨1604, by decide⟩,⟨1605, by decide⟩,⟨1606, by decide⟩,⟨1607, by decide⟩,⟨1608, by decide⟩,⟨1609, by decide⟩,⟨1610, by decide⟩,⟨1611, by decide⟩,⟨1612, by decide⟩,⟨1613, by decide⟩,⟨1614, by decide⟩,⟨1615, by decide⟩]
def part5 : List (Fin 77381) := [⟨1616, by decide⟩,⟨1617, by decide⟩,⟨1618, by decide⟩,⟨1619, by decide⟩,⟨1620, by decide⟩,⟨1621, by decide⟩,⟨1622, by decide⟩,⟨1623, by decide⟩,⟨1624, by decide⟩,⟨1625, by decide⟩,⟨1626, by decide⟩,⟨1627, by decide⟩,⟨1628, by decide⟩,⟨1629, by decide⟩,⟨1630, by decide⟩,⟨1631, by decide⟩]
def part6 : List (Fin 77381) := [⟨1632, by decide⟩,⟨1633, by decide⟩,⟨1634, by decide⟩,⟨1635, by decide⟩,⟨1636, by decide⟩,⟨1637, by decide⟩,⟨1638, by decide⟩,⟨1639, by decide⟩,⟨1640, by decide⟩,⟨1641, by decide⟩,⟨1642, by decide⟩,⟨1643, by decide⟩,⟨1644, by decide⟩,⟨1645, by decide⟩,⟨1646, by decide⟩,⟨1647, by decide⟩]
def part7 : List (Fin 77381) := [⟨1648, by decide⟩,⟨1649, by decide⟩,⟨1650, by decide⟩,⟨1651, by decide⟩,⟨1652, by decide⟩,⟨1653, by decide⟩,⟨1654, by decide⟩,⟨1655, by decide⟩,⟨1656, by decide⟩,⟨1657, by decide⟩,⟨1658, by decide⟩,⟨1659, by decide⟩,⟨1660, by decide⟩,⟨1661, by decide⟩,⟨1662, by decide⟩,⟨1663, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨6, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨6, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P06H0
