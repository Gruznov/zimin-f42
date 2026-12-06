import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31969`: IDs 31969 … 32096

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31969 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31969
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31969, by decide⟩,⟨31970, by decide⟩,⟨31971, by decide⟩,⟨31972, by decide⟩,⟨31973, by decide⟩,⟨31974, by decide⟩,⟨31975, by decide⟩,⟨31976, by decide⟩,⟨31977, by decide⟩,⟨31978, by decide⟩,⟨31979, by decide⟩,⟨31980, by decide⟩,⟨31981, by decide⟩,⟨31982, by decide⟩,⟨31983, by decide⟩,⟨31984, by decide⟩]
def part1 : List (Fin 77381) := [⟨31985, by decide⟩,⟨31986, by decide⟩,⟨31987, by decide⟩,⟨31988, by decide⟩,⟨31989, by decide⟩,⟨31990, by decide⟩,⟨31991, by decide⟩,⟨31992, by decide⟩,⟨31993, by decide⟩,⟨31994, by decide⟩,⟨31995, by decide⟩,⟨31996, by decide⟩,⟨31997, by decide⟩,⟨31998, by decide⟩,⟨31999, by decide⟩,⟨32000, by decide⟩]
def part2 : List (Fin 77381) := [⟨32001, by decide⟩,⟨32002, by decide⟩,⟨32003, by decide⟩,⟨32004, by decide⟩,⟨32005, by decide⟩,⟨32006, by decide⟩,⟨32007, by decide⟩,⟨32008, by decide⟩,⟨32009, by decide⟩,⟨32010, by decide⟩,⟨32011, by decide⟩,⟨32012, by decide⟩,⟨32013, by decide⟩,⟨32014, by decide⟩,⟨32015, by decide⟩,⟨32016, by decide⟩]
def part3 : List (Fin 77381) := [⟨32017, by decide⟩,⟨32018, by decide⟩,⟨32019, by decide⟩,⟨32020, by decide⟩,⟨32021, by decide⟩,⟨32022, by decide⟩,⟨32023, by decide⟩,⟨32024, by decide⟩,⟨32025, by decide⟩,⟨32026, by decide⟩,⟨32027, by decide⟩,⟨32028, by decide⟩,⟨32029, by decide⟩,⟨32030, by decide⟩,⟨32031, by decide⟩,⟨32032, by decide⟩]
def part4 : List (Fin 77381) := [⟨32033, by decide⟩,⟨32034, by decide⟩,⟨32035, by decide⟩,⟨32036, by decide⟩,⟨32037, by decide⟩,⟨32038, by decide⟩,⟨32039, by decide⟩,⟨32040, by decide⟩,⟨32041, by decide⟩,⟨32042, by decide⟩,⟨32043, by decide⟩,⟨32044, by decide⟩,⟨32045, by decide⟩,⟨32046, by decide⟩,⟨32047, by decide⟩,⟨32048, by decide⟩]
def part5 : List (Fin 77381) := [⟨32049, by decide⟩,⟨32050, by decide⟩,⟨32051, by decide⟩,⟨32052, by decide⟩,⟨32053, by decide⟩,⟨32054, by decide⟩,⟨32055, by decide⟩,⟨32056, by decide⟩,⟨32057, by decide⟩,⟨32058, by decide⟩,⟨32059, by decide⟩,⟨32060, by decide⟩,⟨32061, by decide⟩,⟨32062, by decide⟩,⟨32063, by decide⟩,⟨32064, by decide⟩]
def part6 : List (Fin 77381) := [⟨32065, by decide⟩,⟨32066, by decide⟩,⟨32067, by decide⟩,⟨32068, by decide⟩,⟨32069, by decide⟩,⟨32070, by decide⟩,⟨32071, by decide⟩,⟨32072, by decide⟩,⟨32073, by decide⟩,⟨32074, by decide⟩,⟨32075, by decide⟩,⟨32076, by decide⟩,⟨32077, by decide⟩,⟨32078, by decide⟩,⟨32079, by decide⟩,⟨32080, by decide⟩]
def part7 : List (Fin 77381) := [⟨32081, by decide⟩,⟨32082, by decide⟩,⟨32083, by decide⟩,⟨32084, by decide⟩,⟨32085, by decide⟩,⟨32086, by decide⟩,⟨32087, by decide⟩,⟨32088, by decide⟩,⟨32089, by decide⟩,⟨32090, by decide⟩,⟨32091, by decide⟩,⟨32092, by decide⟩,⟨32093, by decide⟩,⟨32094, by decide⟩,⟨32095, by decide⟩,⟨32096, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31969 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31969 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31969
