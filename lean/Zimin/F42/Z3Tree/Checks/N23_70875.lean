import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70875`: IDs 70875 … 71002

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70875 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70875
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70875, by decide⟩,⟨70876, by decide⟩,⟨70877, by decide⟩,⟨70878, by decide⟩,⟨70879, by decide⟩,⟨70880, by decide⟩,⟨70881, by decide⟩,⟨70882, by decide⟩,⟨70883, by decide⟩,⟨70884, by decide⟩,⟨70885, by decide⟩,⟨70886, by decide⟩,⟨70887, by decide⟩,⟨70888, by decide⟩,⟨70889, by decide⟩,⟨70890, by decide⟩]
def part1 : List (Fin 77381) := [⟨70891, by decide⟩,⟨70892, by decide⟩,⟨70893, by decide⟩,⟨70894, by decide⟩,⟨70895, by decide⟩,⟨70896, by decide⟩,⟨70897, by decide⟩,⟨70898, by decide⟩,⟨70899, by decide⟩,⟨70900, by decide⟩,⟨70901, by decide⟩,⟨70902, by decide⟩,⟨70903, by decide⟩,⟨70904, by decide⟩,⟨70905, by decide⟩,⟨70906, by decide⟩]
def part2 : List (Fin 77381) := [⟨70907, by decide⟩,⟨70908, by decide⟩,⟨70909, by decide⟩,⟨70910, by decide⟩,⟨70911, by decide⟩,⟨70912, by decide⟩,⟨70913, by decide⟩,⟨70914, by decide⟩,⟨70915, by decide⟩,⟨70916, by decide⟩,⟨70917, by decide⟩,⟨70918, by decide⟩,⟨70919, by decide⟩,⟨70920, by decide⟩,⟨70921, by decide⟩,⟨70922, by decide⟩]
def part3 : List (Fin 77381) := [⟨70923, by decide⟩,⟨70924, by decide⟩,⟨70925, by decide⟩,⟨70926, by decide⟩,⟨70927, by decide⟩,⟨70928, by decide⟩,⟨70929, by decide⟩,⟨70930, by decide⟩,⟨70931, by decide⟩,⟨70932, by decide⟩,⟨70933, by decide⟩,⟨70934, by decide⟩,⟨70935, by decide⟩,⟨70936, by decide⟩,⟨70937, by decide⟩,⟨70938, by decide⟩]
def part4 : List (Fin 77381) := [⟨70939, by decide⟩,⟨70940, by decide⟩,⟨70941, by decide⟩,⟨70942, by decide⟩,⟨70943, by decide⟩,⟨70944, by decide⟩,⟨70945, by decide⟩,⟨70946, by decide⟩,⟨70947, by decide⟩,⟨70948, by decide⟩,⟨70949, by decide⟩,⟨70950, by decide⟩,⟨70951, by decide⟩,⟨70952, by decide⟩,⟨70953, by decide⟩,⟨70954, by decide⟩]
def part5 : List (Fin 77381) := [⟨70955, by decide⟩,⟨70956, by decide⟩,⟨70957, by decide⟩,⟨70958, by decide⟩,⟨70959, by decide⟩,⟨70960, by decide⟩,⟨70961, by decide⟩,⟨70962, by decide⟩,⟨70963, by decide⟩,⟨70964, by decide⟩,⟨70965, by decide⟩,⟨70966, by decide⟩,⟨70967, by decide⟩,⟨70968, by decide⟩,⟨70969, by decide⟩,⟨70970, by decide⟩]
def part6 : List (Fin 77381) := [⟨70971, by decide⟩,⟨70972, by decide⟩,⟨70973, by decide⟩,⟨70974, by decide⟩,⟨70975, by decide⟩,⟨70976, by decide⟩,⟨70977, by decide⟩,⟨70978, by decide⟩,⟨70979, by decide⟩,⟨70980, by decide⟩,⟨70981, by decide⟩,⟨70982, by decide⟩,⟨70983, by decide⟩,⟨70984, by decide⟩,⟨70985, by decide⟩,⟨70986, by decide⟩]
def part7 : List (Fin 77381) := [⟨70987, by decide⟩,⟨70988, by decide⟩,⟨70989, by decide⟩,⟨70990, by decide⟩,⟨70991, by decide⟩,⟨70992, by decide⟩,⟨70993, by decide⟩,⟨70994, by decide⟩,⟨70995, by decide⟩,⟨70996, by decide⟩,⟨70997, by decide⟩,⟨70998, by decide⟩,⟨70999, by decide⟩,⟨71000, by decide⟩,⟨71001, by decide⟩,⟨71002, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70875 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70875 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70875
