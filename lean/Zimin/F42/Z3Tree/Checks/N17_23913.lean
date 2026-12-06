import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23913`: IDs 23913 … 24040

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23913 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23913
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23913, by decide⟩,⟨23914, by decide⟩,⟨23915, by decide⟩,⟨23916, by decide⟩,⟨23917, by decide⟩,⟨23918, by decide⟩,⟨23919, by decide⟩,⟨23920, by decide⟩,⟨23921, by decide⟩,⟨23922, by decide⟩,⟨23923, by decide⟩,⟨23924, by decide⟩,⟨23925, by decide⟩,⟨23926, by decide⟩,⟨23927, by decide⟩,⟨23928, by decide⟩]
def part1 : List (Fin 77381) := [⟨23929, by decide⟩,⟨23930, by decide⟩,⟨23931, by decide⟩,⟨23932, by decide⟩,⟨23933, by decide⟩,⟨23934, by decide⟩,⟨23935, by decide⟩,⟨23936, by decide⟩,⟨23937, by decide⟩,⟨23938, by decide⟩,⟨23939, by decide⟩,⟨23940, by decide⟩,⟨23941, by decide⟩,⟨23942, by decide⟩,⟨23943, by decide⟩,⟨23944, by decide⟩]
def part2 : List (Fin 77381) := [⟨23945, by decide⟩,⟨23946, by decide⟩,⟨23947, by decide⟩,⟨23948, by decide⟩,⟨23949, by decide⟩,⟨23950, by decide⟩,⟨23951, by decide⟩,⟨23952, by decide⟩,⟨23953, by decide⟩,⟨23954, by decide⟩,⟨23955, by decide⟩,⟨23956, by decide⟩,⟨23957, by decide⟩,⟨23958, by decide⟩,⟨23959, by decide⟩,⟨23960, by decide⟩]
def part3 : List (Fin 77381) := [⟨23961, by decide⟩,⟨23962, by decide⟩,⟨23963, by decide⟩,⟨23964, by decide⟩,⟨23965, by decide⟩,⟨23966, by decide⟩,⟨23967, by decide⟩,⟨23968, by decide⟩,⟨23969, by decide⟩,⟨23970, by decide⟩,⟨23971, by decide⟩,⟨23972, by decide⟩,⟨23973, by decide⟩,⟨23974, by decide⟩,⟨23975, by decide⟩,⟨23976, by decide⟩]
def part4 : List (Fin 77381) := [⟨23977, by decide⟩,⟨23978, by decide⟩,⟨23979, by decide⟩,⟨23980, by decide⟩,⟨23981, by decide⟩,⟨23982, by decide⟩,⟨23983, by decide⟩,⟨23984, by decide⟩,⟨23985, by decide⟩,⟨23986, by decide⟩,⟨23987, by decide⟩,⟨23988, by decide⟩,⟨23989, by decide⟩,⟨23990, by decide⟩,⟨23991, by decide⟩,⟨23992, by decide⟩]
def part5 : List (Fin 77381) := [⟨23993, by decide⟩,⟨23994, by decide⟩,⟨23995, by decide⟩,⟨23996, by decide⟩,⟨23997, by decide⟩,⟨23998, by decide⟩,⟨23999, by decide⟩,⟨24000, by decide⟩,⟨24001, by decide⟩,⟨24002, by decide⟩,⟨24003, by decide⟩,⟨24004, by decide⟩,⟨24005, by decide⟩,⟨24006, by decide⟩,⟨24007, by decide⟩,⟨24008, by decide⟩]
def part6 : List (Fin 77381) := [⟨24009, by decide⟩,⟨24010, by decide⟩,⟨24011, by decide⟩,⟨24012, by decide⟩,⟨24013, by decide⟩,⟨24014, by decide⟩,⟨24015, by decide⟩,⟨24016, by decide⟩,⟨24017, by decide⟩,⟨24018, by decide⟩,⟨24019, by decide⟩,⟨24020, by decide⟩,⟨24021, by decide⟩,⟨24022, by decide⟩,⟨24023, by decide⟩,⟨24024, by decide⟩]
def part7 : List (Fin 77381) := [⟨24025, by decide⟩,⟨24026, by decide⟩,⟨24027, by decide⟩,⟨24028, by decide⟩,⟨24029, by decide⟩,⟨24030, by decide⟩,⟨24031, by decide⟩,⟨24032, by decide⟩,⟨24033, by decide⟩,⟨24034, by decide⟩,⟨24035, by decide⟩,⟨24036, by decide⟩,⟨24037, by decide⟩,⟨24038, by decide⟩,⟨24039, by decide⟩,⟨24040, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23913 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23913 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23913
