import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61979`: IDs 61979 … 62106

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61979 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61979
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61979, by decide⟩,⟨61980, by decide⟩,⟨61981, by decide⟩,⟨61982, by decide⟩,⟨61983, by decide⟩,⟨61984, by decide⟩,⟨61985, by decide⟩,⟨61986, by decide⟩,⟨61987, by decide⟩,⟨61988, by decide⟩,⟨61989, by decide⟩,⟨61990, by decide⟩,⟨61991, by decide⟩,⟨61992, by decide⟩,⟨61993, by decide⟩,⟨61994, by decide⟩]
def part1 : List (Fin 77381) := [⟨61995, by decide⟩,⟨61996, by decide⟩,⟨61997, by decide⟩,⟨61998, by decide⟩,⟨61999, by decide⟩,⟨62000, by decide⟩,⟨62001, by decide⟩,⟨62002, by decide⟩,⟨62003, by decide⟩,⟨62004, by decide⟩,⟨62005, by decide⟩,⟨62006, by decide⟩,⟨62007, by decide⟩,⟨62008, by decide⟩,⟨62009, by decide⟩,⟨62010, by decide⟩]
def part2 : List (Fin 77381) := [⟨62011, by decide⟩,⟨62012, by decide⟩,⟨62013, by decide⟩,⟨62014, by decide⟩,⟨62015, by decide⟩,⟨62016, by decide⟩,⟨62017, by decide⟩,⟨62018, by decide⟩,⟨62019, by decide⟩,⟨62020, by decide⟩,⟨62021, by decide⟩,⟨62022, by decide⟩,⟨62023, by decide⟩,⟨62024, by decide⟩,⟨62025, by decide⟩,⟨62026, by decide⟩]
def part3 : List (Fin 77381) := [⟨62027, by decide⟩,⟨62028, by decide⟩,⟨62029, by decide⟩,⟨62030, by decide⟩,⟨62031, by decide⟩,⟨62032, by decide⟩,⟨62033, by decide⟩,⟨62034, by decide⟩,⟨62035, by decide⟩,⟨62036, by decide⟩,⟨62037, by decide⟩,⟨62038, by decide⟩,⟨62039, by decide⟩,⟨62040, by decide⟩,⟨62041, by decide⟩,⟨62042, by decide⟩]
def part4 : List (Fin 77381) := [⟨62043, by decide⟩,⟨62044, by decide⟩,⟨62045, by decide⟩,⟨62046, by decide⟩,⟨62047, by decide⟩,⟨62048, by decide⟩,⟨62049, by decide⟩,⟨62050, by decide⟩,⟨62051, by decide⟩,⟨62052, by decide⟩,⟨62053, by decide⟩,⟨62054, by decide⟩,⟨62055, by decide⟩,⟨62056, by decide⟩,⟨62057, by decide⟩,⟨62058, by decide⟩]
def part5 : List (Fin 77381) := [⟨62059, by decide⟩,⟨62060, by decide⟩,⟨62061, by decide⟩,⟨62062, by decide⟩,⟨62063, by decide⟩,⟨62064, by decide⟩,⟨62065, by decide⟩,⟨62066, by decide⟩,⟨62067, by decide⟩,⟨62068, by decide⟩,⟨62069, by decide⟩,⟨62070, by decide⟩,⟨62071, by decide⟩,⟨62072, by decide⟩,⟨62073, by decide⟩,⟨62074, by decide⟩]
def part6 : List (Fin 77381) := [⟨62075, by decide⟩,⟨62076, by decide⟩,⟨62077, by decide⟩,⟨62078, by decide⟩,⟨62079, by decide⟩,⟨62080, by decide⟩,⟨62081, by decide⟩,⟨62082, by decide⟩,⟨62083, by decide⟩,⟨62084, by decide⟩,⟨62085, by decide⟩,⟨62086, by decide⟩,⟨62087, by decide⟩,⟨62088, by decide⟩,⟨62089, by decide⟩,⟨62090, by decide⟩]
def part7 : List (Fin 77381) := [⟨62091, by decide⟩,⟨62092, by decide⟩,⟨62093, by decide⟩,⟨62094, by decide⟩,⟨62095, by decide⟩,⟨62096, by decide⟩,⟨62097, by decide⟩,⟨62098, by decide⟩,⟨62099, by decide⟩,⟨62100, by decide⟩,⟨62101, by decide⟩,⟨62102, by decide⟩,⟨62103, by decide⟩,⟨62104, by decide⟩,⟨62105, by decide⟩,⟨62106, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61979 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61979 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61979
