import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P06H1`: IDs 1664 … 1791

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 6 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P06H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1664, by decide⟩,⟨1665, by decide⟩,⟨1666, by decide⟩,⟨1667, by decide⟩,⟨1668, by decide⟩,⟨1669, by decide⟩,⟨1670, by decide⟩,⟨1671, by decide⟩,⟨1672, by decide⟩,⟨1673, by decide⟩,⟨1674, by decide⟩,⟨1675, by decide⟩,⟨1676, by decide⟩,⟨1677, by decide⟩,⟨1678, by decide⟩,⟨1679, by decide⟩]
def part1 : List (Fin 77381) := [⟨1680, by decide⟩,⟨1681, by decide⟩,⟨1682, by decide⟩,⟨1683, by decide⟩,⟨1684, by decide⟩,⟨1685, by decide⟩,⟨1686, by decide⟩,⟨1687, by decide⟩,⟨1688, by decide⟩,⟨1689, by decide⟩,⟨1690, by decide⟩,⟨1691, by decide⟩,⟨1692, by decide⟩,⟨1693, by decide⟩,⟨1694, by decide⟩,⟨1695, by decide⟩]
def part2 : List (Fin 77381) := [⟨1696, by decide⟩,⟨1697, by decide⟩,⟨1698, by decide⟩,⟨1699, by decide⟩,⟨1700, by decide⟩,⟨1701, by decide⟩,⟨1702, by decide⟩,⟨1703, by decide⟩,⟨1704, by decide⟩,⟨1705, by decide⟩,⟨1706, by decide⟩,⟨1707, by decide⟩,⟨1708, by decide⟩,⟨1709, by decide⟩,⟨1710, by decide⟩,⟨1711, by decide⟩]
def part3 : List (Fin 77381) := [⟨1712, by decide⟩,⟨1713, by decide⟩,⟨1714, by decide⟩,⟨1715, by decide⟩,⟨1716, by decide⟩,⟨1717, by decide⟩,⟨1718, by decide⟩,⟨1719, by decide⟩,⟨1720, by decide⟩,⟨1721, by decide⟩,⟨1722, by decide⟩,⟨1723, by decide⟩,⟨1724, by decide⟩,⟨1725, by decide⟩,⟨1726, by decide⟩,⟨1727, by decide⟩]
def part4 : List (Fin 77381) := [⟨1728, by decide⟩,⟨1729, by decide⟩,⟨1730, by decide⟩,⟨1731, by decide⟩,⟨1732, by decide⟩,⟨1733, by decide⟩,⟨1734, by decide⟩,⟨1735, by decide⟩,⟨1736, by decide⟩,⟨1737, by decide⟩,⟨1738, by decide⟩,⟨1739, by decide⟩,⟨1740, by decide⟩,⟨1741, by decide⟩,⟨1742, by decide⟩,⟨1743, by decide⟩]
def part5 : List (Fin 77381) := [⟨1744, by decide⟩,⟨1745, by decide⟩,⟨1746, by decide⟩,⟨1747, by decide⟩,⟨1748, by decide⟩,⟨1749, by decide⟩,⟨1750, by decide⟩,⟨1751, by decide⟩,⟨1752, by decide⟩,⟨1753, by decide⟩,⟨1754, by decide⟩,⟨1755, by decide⟩,⟨1756, by decide⟩,⟨1757, by decide⟩,⟨1758, by decide⟩,⟨1759, by decide⟩]
def part6 : List (Fin 77381) := [⟨1760, by decide⟩,⟨1761, by decide⟩,⟨1762, by decide⟩,⟨1763, by decide⟩,⟨1764, by decide⟩,⟨1765, by decide⟩,⟨1766, by decide⟩,⟨1767, by decide⟩,⟨1768, by decide⟩,⟨1769, by decide⟩,⟨1770, by decide⟩,⟨1771, by decide⟩,⟨1772, by decide⟩,⟨1773, by decide⟩,⟨1774, by decide⟩,⟨1775, by decide⟩]
def part7 : List (Fin 77381) := [⟨1776, by decide⟩,⟨1777, by decide⟩,⟨1778, by decide⟩,⟨1779, by decide⟩,⟨1780, by decide⟩,⟨1781, by decide⟩,⟨1782, by decide⟩,⟨1783, by decide⟩,⟨1784, by decide⟩,⟨1785, by decide⟩,⟨1786, by decide⟩,⟨1787, by decide⟩,⟨1788, by decide⟩,⟨1789, by decide⟩,⟨1790, by decide⟩,⟨1791, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨6, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨6, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P06H1
