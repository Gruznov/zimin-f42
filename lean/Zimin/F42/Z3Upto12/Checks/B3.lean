import Zimin.F42.Z3Upto12.Rows12

/-!
# Z3Upto12 — check module `B3`: IDs 1883 … 2010

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the extended table
and every live child below 4219 (`brOkQN`), over `List.range' 1883 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.B3
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898]
def part1 : List ℕ := [1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914]
def part2 : List ℕ := [1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930]
def part3 : List ℕ := [1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946]
def part4 : List ℕ := [1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962]
def part5 : List ℕ := [1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974, 1975, 1976, 1977, 1978]
def part6 : List ℕ := [1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994]
def part7 : List ℕ := [1995, 1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 1883 128 := by decide
theorem part0_checked : part0.all brOkQN = true := by decide
theorem part1_checked : part1.all brOkQN = true := by decide
theorem part2_checked : part2.all brOkQN = true := by decide
theorem part3_checked : part3.all brOkQN = true := by decide
theorem part4_checked : part4.all brOkQN = true := by decide
theorem part5_checked : part5.all brOkQN = true := by decide
theorem part6_checked : part6.all brOkQN = true := by decide
theorem part7_checked : part7.all brOkQN = true := by decide
theorem chunk_checked : (List.range' 1883 128).all brOkQN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkQN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkQN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkQN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkQN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkQN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkQN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkQN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.B3
