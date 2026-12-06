import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P07H0`: IDs 1792 … 1919

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 7 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P07H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1792, by decide⟩,⟨1793, by decide⟩,⟨1794, by decide⟩,⟨1795, by decide⟩,⟨1796, by decide⟩,⟨1797, by decide⟩,⟨1798, by decide⟩,⟨1799, by decide⟩,⟨1800, by decide⟩,⟨1801, by decide⟩,⟨1802, by decide⟩,⟨1803, by decide⟩,⟨1804, by decide⟩,⟨1805, by decide⟩,⟨1806, by decide⟩,⟨1807, by decide⟩]
def part1 : List (Fin 77381) := [⟨1808, by decide⟩,⟨1809, by decide⟩,⟨1810, by decide⟩,⟨1811, by decide⟩,⟨1812, by decide⟩,⟨1813, by decide⟩,⟨1814, by decide⟩,⟨1815, by decide⟩,⟨1816, by decide⟩,⟨1817, by decide⟩,⟨1818, by decide⟩,⟨1819, by decide⟩,⟨1820, by decide⟩,⟨1821, by decide⟩,⟨1822, by decide⟩,⟨1823, by decide⟩]
def part2 : List (Fin 77381) := [⟨1824, by decide⟩,⟨1825, by decide⟩,⟨1826, by decide⟩,⟨1827, by decide⟩,⟨1828, by decide⟩,⟨1829, by decide⟩,⟨1830, by decide⟩,⟨1831, by decide⟩,⟨1832, by decide⟩,⟨1833, by decide⟩,⟨1834, by decide⟩,⟨1835, by decide⟩,⟨1836, by decide⟩,⟨1837, by decide⟩,⟨1838, by decide⟩,⟨1839, by decide⟩]
def part3 : List (Fin 77381) := [⟨1840, by decide⟩,⟨1841, by decide⟩,⟨1842, by decide⟩,⟨1843, by decide⟩,⟨1844, by decide⟩,⟨1845, by decide⟩,⟨1846, by decide⟩,⟨1847, by decide⟩,⟨1848, by decide⟩,⟨1849, by decide⟩,⟨1850, by decide⟩,⟨1851, by decide⟩,⟨1852, by decide⟩,⟨1853, by decide⟩,⟨1854, by decide⟩,⟨1855, by decide⟩]
def part4 : List (Fin 77381) := [⟨1856, by decide⟩,⟨1857, by decide⟩,⟨1858, by decide⟩,⟨1859, by decide⟩,⟨1860, by decide⟩,⟨1861, by decide⟩,⟨1862, by decide⟩,⟨1863, by decide⟩,⟨1864, by decide⟩,⟨1865, by decide⟩,⟨1866, by decide⟩,⟨1867, by decide⟩,⟨1868, by decide⟩,⟨1869, by decide⟩,⟨1870, by decide⟩,⟨1871, by decide⟩]
def part5 : List (Fin 77381) := [⟨1872, by decide⟩,⟨1873, by decide⟩,⟨1874, by decide⟩,⟨1875, by decide⟩,⟨1876, by decide⟩,⟨1877, by decide⟩,⟨1878, by decide⟩,⟨1879, by decide⟩,⟨1880, by decide⟩,⟨1881, by decide⟩,⟨1882, by decide⟩,⟨1883, by decide⟩,⟨1884, by decide⟩,⟨1885, by decide⟩,⟨1886, by decide⟩,⟨1887, by decide⟩]
def part6 : List (Fin 77381) := [⟨1888, by decide⟩,⟨1889, by decide⟩,⟨1890, by decide⟩,⟨1891, by decide⟩,⟨1892, by decide⟩,⟨1893, by decide⟩,⟨1894, by decide⟩,⟨1895, by decide⟩,⟨1896, by decide⟩,⟨1897, by decide⟩,⟨1898, by decide⟩,⟨1899, by decide⟩,⟨1900, by decide⟩,⟨1901, by decide⟩,⟨1902, by decide⟩,⟨1903, by decide⟩]
def part7 : List (Fin 77381) := [⟨1904, by decide⟩,⟨1905, by decide⟩,⟨1906, by decide⟩,⟨1907, by decide⟩,⟨1908, by decide⟩,⟨1909, by decide⟩,⟨1910, by decide⟩,⟨1911, by decide⟩,⟨1912, by decide⟩,⟨1913, by decide⟩,⟨1914, by decide⟩,⟨1915, by decide⟩,⟨1916, by decide⟩,⟨1917, by decide⟩,⟨1918, by decide⟩,⟨1919, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨7, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨7, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P07H0
