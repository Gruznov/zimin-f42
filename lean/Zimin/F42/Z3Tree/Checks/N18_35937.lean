import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35937`: IDs 35937 … 36064

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35937 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35937
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35937, by decide⟩,⟨35938, by decide⟩,⟨35939, by decide⟩,⟨35940, by decide⟩,⟨35941, by decide⟩,⟨35942, by decide⟩,⟨35943, by decide⟩,⟨35944, by decide⟩,⟨35945, by decide⟩,⟨35946, by decide⟩,⟨35947, by decide⟩,⟨35948, by decide⟩,⟨35949, by decide⟩,⟨35950, by decide⟩,⟨35951, by decide⟩,⟨35952, by decide⟩]
def part1 : List (Fin 77381) := [⟨35953, by decide⟩,⟨35954, by decide⟩,⟨35955, by decide⟩,⟨35956, by decide⟩,⟨35957, by decide⟩,⟨35958, by decide⟩,⟨35959, by decide⟩,⟨35960, by decide⟩,⟨35961, by decide⟩,⟨35962, by decide⟩,⟨35963, by decide⟩,⟨35964, by decide⟩,⟨35965, by decide⟩,⟨35966, by decide⟩,⟨35967, by decide⟩,⟨35968, by decide⟩]
def part2 : List (Fin 77381) := [⟨35969, by decide⟩,⟨35970, by decide⟩,⟨35971, by decide⟩,⟨35972, by decide⟩,⟨35973, by decide⟩,⟨35974, by decide⟩,⟨35975, by decide⟩,⟨35976, by decide⟩,⟨35977, by decide⟩,⟨35978, by decide⟩,⟨35979, by decide⟩,⟨35980, by decide⟩,⟨35981, by decide⟩,⟨35982, by decide⟩,⟨35983, by decide⟩,⟨35984, by decide⟩]
def part3 : List (Fin 77381) := [⟨35985, by decide⟩,⟨35986, by decide⟩,⟨35987, by decide⟩,⟨35988, by decide⟩,⟨35989, by decide⟩,⟨35990, by decide⟩,⟨35991, by decide⟩,⟨35992, by decide⟩,⟨35993, by decide⟩,⟨35994, by decide⟩,⟨35995, by decide⟩,⟨35996, by decide⟩,⟨35997, by decide⟩,⟨35998, by decide⟩,⟨35999, by decide⟩,⟨36000, by decide⟩]
def part4 : List (Fin 77381) := [⟨36001, by decide⟩,⟨36002, by decide⟩,⟨36003, by decide⟩,⟨36004, by decide⟩,⟨36005, by decide⟩,⟨36006, by decide⟩,⟨36007, by decide⟩,⟨36008, by decide⟩,⟨36009, by decide⟩,⟨36010, by decide⟩,⟨36011, by decide⟩,⟨36012, by decide⟩,⟨36013, by decide⟩,⟨36014, by decide⟩,⟨36015, by decide⟩,⟨36016, by decide⟩]
def part5 : List (Fin 77381) := [⟨36017, by decide⟩,⟨36018, by decide⟩,⟨36019, by decide⟩,⟨36020, by decide⟩,⟨36021, by decide⟩,⟨36022, by decide⟩,⟨36023, by decide⟩,⟨36024, by decide⟩,⟨36025, by decide⟩,⟨36026, by decide⟩,⟨36027, by decide⟩,⟨36028, by decide⟩,⟨36029, by decide⟩,⟨36030, by decide⟩,⟨36031, by decide⟩,⟨36032, by decide⟩]
def part6 : List (Fin 77381) := [⟨36033, by decide⟩,⟨36034, by decide⟩,⟨36035, by decide⟩,⟨36036, by decide⟩,⟨36037, by decide⟩,⟨36038, by decide⟩,⟨36039, by decide⟩,⟨36040, by decide⟩,⟨36041, by decide⟩,⟨36042, by decide⟩,⟨36043, by decide⟩,⟨36044, by decide⟩,⟨36045, by decide⟩,⟨36046, by decide⟩,⟨36047, by decide⟩,⟨36048, by decide⟩]
def part7 : List (Fin 77381) := [⟨36049, by decide⟩,⟨36050, by decide⟩,⟨36051, by decide⟩,⟨36052, by decide⟩,⟨36053, by decide⟩,⟨36054, by decide⟩,⟨36055, by decide⟩,⟨36056, by decide⟩,⟨36057, by decide⟩,⟨36058, by decide⟩,⟨36059, by decide⟩,⟨36060, by decide⟩,⟨36061, by decide⟩,⟨36062, by decide⟩,⟨36063, by decide⟩,⟨36064, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35937 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35937 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35937
