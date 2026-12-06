import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22889`: IDs 22889 … 23016

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22889 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22889
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22889, by decide⟩,⟨22890, by decide⟩,⟨22891, by decide⟩,⟨22892, by decide⟩,⟨22893, by decide⟩,⟨22894, by decide⟩,⟨22895, by decide⟩,⟨22896, by decide⟩,⟨22897, by decide⟩,⟨22898, by decide⟩,⟨22899, by decide⟩,⟨22900, by decide⟩,⟨22901, by decide⟩,⟨22902, by decide⟩,⟨22903, by decide⟩,⟨22904, by decide⟩]
def part1 : List (Fin 77381) := [⟨22905, by decide⟩,⟨22906, by decide⟩,⟨22907, by decide⟩,⟨22908, by decide⟩,⟨22909, by decide⟩,⟨22910, by decide⟩,⟨22911, by decide⟩,⟨22912, by decide⟩,⟨22913, by decide⟩,⟨22914, by decide⟩,⟨22915, by decide⟩,⟨22916, by decide⟩,⟨22917, by decide⟩,⟨22918, by decide⟩,⟨22919, by decide⟩,⟨22920, by decide⟩]
def part2 : List (Fin 77381) := [⟨22921, by decide⟩,⟨22922, by decide⟩,⟨22923, by decide⟩,⟨22924, by decide⟩,⟨22925, by decide⟩,⟨22926, by decide⟩,⟨22927, by decide⟩,⟨22928, by decide⟩,⟨22929, by decide⟩,⟨22930, by decide⟩,⟨22931, by decide⟩,⟨22932, by decide⟩,⟨22933, by decide⟩,⟨22934, by decide⟩,⟨22935, by decide⟩,⟨22936, by decide⟩]
def part3 : List (Fin 77381) := [⟨22937, by decide⟩,⟨22938, by decide⟩,⟨22939, by decide⟩,⟨22940, by decide⟩,⟨22941, by decide⟩,⟨22942, by decide⟩,⟨22943, by decide⟩,⟨22944, by decide⟩,⟨22945, by decide⟩,⟨22946, by decide⟩,⟨22947, by decide⟩,⟨22948, by decide⟩,⟨22949, by decide⟩,⟨22950, by decide⟩,⟨22951, by decide⟩,⟨22952, by decide⟩]
def part4 : List (Fin 77381) := [⟨22953, by decide⟩,⟨22954, by decide⟩,⟨22955, by decide⟩,⟨22956, by decide⟩,⟨22957, by decide⟩,⟨22958, by decide⟩,⟨22959, by decide⟩,⟨22960, by decide⟩,⟨22961, by decide⟩,⟨22962, by decide⟩,⟨22963, by decide⟩,⟨22964, by decide⟩,⟨22965, by decide⟩,⟨22966, by decide⟩,⟨22967, by decide⟩,⟨22968, by decide⟩]
def part5 : List (Fin 77381) := [⟨22969, by decide⟩,⟨22970, by decide⟩,⟨22971, by decide⟩,⟨22972, by decide⟩,⟨22973, by decide⟩,⟨22974, by decide⟩,⟨22975, by decide⟩,⟨22976, by decide⟩,⟨22977, by decide⟩,⟨22978, by decide⟩,⟨22979, by decide⟩,⟨22980, by decide⟩,⟨22981, by decide⟩,⟨22982, by decide⟩,⟨22983, by decide⟩,⟨22984, by decide⟩]
def part6 : List (Fin 77381) := [⟨22985, by decide⟩,⟨22986, by decide⟩,⟨22987, by decide⟩,⟨22988, by decide⟩,⟨22989, by decide⟩,⟨22990, by decide⟩,⟨22991, by decide⟩,⟨22992, by decide⟩,⟨22993, by decide⟩,⟨22994, by decide⟩,⟨22995, by decide⟩,⟨22996, by decide⟩,⟨22997, by decide⟩,⟨22998, by decide⟩,⟨22999, by decide⟩,⟨23000, by decide⟩]
def part7 : List (Fin 77381) := [⟨23001, by decide⟩,⟨23002, by decide⟩,⟨23003, by decide⟩,⟨23004, by decide⟩,⟨23005, by decide⟩,⟨23006, by decide⟩,⟨23007, by decide⟩,⟨23008, by decide⟩,⟨23009, by decide⟩,⟨23010, by decide⟩,⟨23011, by decide⟩,⟨23012, by decide⟩,⟨23013, by decide⟩,⟨23014, by decide⟩,⟨23015, by decide⟩,⟨23016, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22889 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22889 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22889
