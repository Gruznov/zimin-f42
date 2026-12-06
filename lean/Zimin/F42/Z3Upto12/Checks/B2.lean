import Zimin.F42.Z3Upto12.Rows12

/-!
# Z3Upto12 — check module `B2`: IDs 1755 … 1882

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the extended table
and every live child below 4219 (`brOkQN`), over `List.range' 1755 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.B2
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770]
def part1 : List ℕ := [1771, 1772, 1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786]
def part2 : List ℕ := [1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802]
def part3 : List ℕ := [1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818]
def part4 : List ℕ := [1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834]
def part5 : List ℕ := [1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850]
def part6 : List ℕ := [1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866]
def part7 : List ℕ := [1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 1755 128 := by decide
theorem part0_checked : part0.all brOkQN = true := by decide
theorem part1_checked : part1.all brOkQN = true := by decide
theorem part2_checked : part2.all brOkQN = true := by decide
theorem part3_checked : part3.all brOkQN = true := by decide
theorem part4_checked : part4.all brOkQN = true := by decide
theorem part5_checked : part5.all brOkQN = true := by decide
theorem part6_checked : part6.all brOkQN = true := by decide
theorem part7_checked : part7.all brOkQN = true := by decide
theorem chunk_checked : (List.range' 1755 128).all brOkQN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkQN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkQN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkQN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkQN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkQN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkQN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkQN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.B2
