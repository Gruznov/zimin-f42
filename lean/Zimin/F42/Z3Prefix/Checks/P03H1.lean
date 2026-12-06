import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P03H1`: IDs 896 … 1023

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 3 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P03H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨896, by decide⟩,⟨897, by decide⟩,⟨898, by decide⟩,⟨899, by decide⟩,⟨900, by decide⟩,⟨901, by decide⟩,⟨902, by decide⟩,⟨903, by decide⟩,⟨904, by decide⟩,⟨905, by decide⟩,⟨906, by decide⟩,⟨907, by decide⟩,⟨908, by decide⟩,⟨909, by decide⟩,⟨910, by decide⟩,⟨911, by decide⟩]
def part1 : List (Fin 77381) := [⟨912, by decide⟩,⟨913, by decide⟩,⟨914, by decide⟩,⟨915, by decide⟩,⟨916, by decide⟩,⟨917, by decide⟩,⟨918, by decide⟩,⟨919, by decide⟩,⟨920, by decide⟩,⟨921, by decide⟩,⟨922, by decide⟩,⟨923, by decide⟩,⟨924, by decide⟩,⟨925, by decide⟩,⟨926, by decide⟩,⟨927, by decide⟩]
def part2 : List (Fin 77381) := [⟨928, by decide⟩,⟨929, by decide⟩,⟨930, by decide⟩,⟨931, by decide⟩,⟨932, by decide⟩,⟨933, by decide⟩,⟨934, by decide⟩,⟨935, by decide⟩,⟨936, by decide⟩,⟨937, by decide⟩,⟨938, by decide⟩,⟨939, by decide⟩,⟨940, by decide⟩,⟨941, by decide⟩,⟨942, by decide⟩,⟨943, by decide⟩]
def part3 : List (Fin 77381) := [⟨944, by decide⟩,⟨945, by decide⟩,⟨946, by decide⟩,⟨947, by decide⟩,⟨948, by decide⟩,⟨949, by decide⟩,⟨950, by decide⟩,⟨951, by decide⟩,⟨952, by decide⟩,⟨953, by decide⟩,⟨954, by decide⟩,⟨955, by decide⟩,⟨956, by decide⟩,⟨957, by decide⟩,⟨958, by decide⟩,⟨959, by decide⟩]
def part4 : List (Fin 77381) := [⟨960, by decide⟩,⟨961, by decide⟩,⟨962, by decide⟩,⟨963, by decide⟩,⟨964, by decide⟩,⟨965, by decide⟩,⟨966, by decide⟩,⟨967, by decide⟩,⟨968, by decide⟩,⟨969, by decide⟩,⟨970, by decide⟩,⟨971, by decide⟩,⟨972, by decide⟩,⟨973, by decide⟩,⟨974, by decide⟩,⟨975, by decide⟩]
def part5 : List (Fin 77381) := [⟨976, by decide⟩,⟨977, by decide⟩,⟨978, by decide⟩,⟨979, by decide⟩,⟨980, by decide⟩,⟨981, by decide⟩,⟨982, by decide⟩,⟨983, by decide⟩,⟨984, by decide⟩,⟨985, by decide⟩,⟨986, by decide⟩,⟨987, by decide⟩,⟨988, by decide⟩,⟨989, by decide⟩,⟨990, by decide⟩,⟨991, by decide⟩]
def part6 : List (Fin 77381) := [⟨992, by decide⟩,⟨993, by decide⟩,⟨994, by decide⟩,⟨995, by decide⟩,⟨996, by decide⟩,⟨997, by decide⟩,⟨998, by decide⟩,⟨999, by decide⟩,⟨1000, by decide⟩,⟨1001, by decide⟩,⟨1002, by decide⟩,⟨1003, by decide⟩,⟨1004, by decide⟩,⟨1005, by decide⟩,⟨1006, by decide⟩,⟨1007, by decide⟩]
def part7 : List (Fin 77381) := [⟨1008, by decide⟩,⟨1009, by decide⟩,⟨1010, by decide⟩,⟨1011, by decide⟩,⟨1012, by decide⟩,⟨1013, by decide⟩,⟨1014, by decide⟩,⟨1015, by decide⟩,⟨1016, by decide⟩,⟨1017, by decide⟩,⟨1018, by decide⟩,⟨1019, by decide⟩,⟨1020, by decide⟩,⟨1021, by decide⟩,⟨1022, by decide⟩,⟨1023, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨3, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨3, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P03H1
