import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P07H1`: IDs 1920 … 2047

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 7 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P07H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨1920, by decide⟩,⟨1921, by decide⟩,⟨1922, by decide⟩,⟨1923, by decide⟩,⟨1924, by decide⟩,⟨1925, by decide⟩,⟨1926, by decide⟩,⟨1927, by decide⟩,⟨1928, by decide⟩,⟨1929, by decide⟩,⟨1930, by decide⟩,⟨1931, by decide⟩,⟨1932, by decide⟩,⟨1933, by decide⟩,⟨1934, by decide⟩,⟨1935, by decide⟩]
def part1 : List (Fin 77381) := [⟨1936, by decide⟩,⟨1937, by decide⟩,⟨1938, by decide⟩,⟨1939, by decide⟩,⟨1940, by decide⟩,⟨1941, by decide⟩,⟨1942, by decide⟩,⟨1943, by decide⟩,⟨1944, by decide⟩,⟨1945, by decide⟩,⟨1946, by decide⟩,⟨1947, by decide⟩,⟨1948, by decide⟩,⟨1949, by decide⟩,⟨1950, by decide⟩,⟨1951, by decide⟩]
def part2 : List (Fin 77381) := [⟨1952, by decide⟩,⟨1953, by decide⟩,⟨1954, by decide⟩,⟨1955, by decide⟩,⟨1956, by decide⟩,⟨1957, by decide⟩,⟨1958, by decide⟩,⟨1959, by decide⟩,⟨1960, by decide⟩,⟨1961, by decide⟩,⟨1962, by decide⟩,⟨1963, by decide⟩,⟨1964, by decide⟩,⟨1965, by decide⟩,⟨1966, by decide⟩,⟨1967, by decide⟩]
def part3 : List (Fin 77381) := [⟨1968, by decide⟩,⟨1969, by decide⟩,⟨1970, by decide⟩,⟨1971, by decide⟩,⟨1972, by decide⟩,⟨1973, by decide⟩,⟨1974, by decide⟩,⟨1975, by decide⟩,⟨1976, by decide⟩,⟨1977, by decide⟩,⟨1978, by decide⟩,⟨1979, by decide⟩,⟨1980, by decide⟩,⟨1981, by decide⟩,⟨1982, by decide⟩,⟨1983, by decide⟩]
def part4 : List (Fin 77381) := [⟨1984, by decide⟩,⟨1985, by decide⟩,⟨1986, by decide⟩,⟨1987, by decide⟩,⟨1988, by decide⟩,⟨1989, by decide⟩,⟨1990, by decide⟩,⟨1991, by decide⟩,⟨1992, by decide⟩,⟨1993, by decide⟩,⟨1994, by decide⟩,⟨1995, by decide⟩,⟨1996, by decide⟩,⟨1997, by decide⟩,⟨1998, by decide⟩,⟨1999, by decide⟩]
def part5 : List (Fin 77381) := [⟨2000, by decide⟩,⟨2001, by decide⟩,⟨2002, by decide⟩,⟨2003, by decide⟩,⟨2004, by decide⟩,⟨2005, by decide⟩,⟨2006, by decide⟩,⟨2007, by decide⟩,⟨2008, by decide⟩,⟨2009, by decide⟩,⟨2010, by decide⟩,⟨2011, by decide⟩,⟨2012, by decide⟩,⟨2013, by decide⟩,⟨2014, by decide⟩,⟨2015, by decide⟩]
def part6 : List (Fin 77381) := [⟨2016, by decide⟩,⟨2017, by decide⟩,⟨2018, by decide⟩,⟨2019, by decide⟩,⟨2020, by decide⟩,⟨2021, by decide⟩,⟨2022, by decide⟩,⟨2023, by decide⟩,⟨2024, by decide⟩,⟨2025, by decide⟩,⟨2026, by decide⟩,⟨2027, by decide⟩,⟨2028, by decide⟩,⟨2029, by decide⟩,⟨2030, by decide⟩,⟨2031, by decide⟩]
def part7 : List (Fin 77381) := [⟨2032, by decide⟩,⟨2033, by decide⟩,⟨2034, by decide⟩,⟨2035, by decide⟩,⟨2036, by decide⟩,⟨2037, by decide⟩,⟨2038, by decide⟩,⟨2039, by decide⟩,⟨2040, by decide⟩,⟨2041, by decide⟩,⟨2042, by decide⟩,⟨2043, by decide⟩,⟨2044, by decide⟩,⟨2045, by decide⟩,⟨2046, by decide⟩,⟨2047, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨7, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨7, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P07H1
