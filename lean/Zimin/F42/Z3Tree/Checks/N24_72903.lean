import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_72903`: IDs 72903 … 73030

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72903 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_72903
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72903, by decide⟩,⟨72904, by decide⟩,⟨72905, by decide⟩,⟨72906, by decide⟩,⟨72907, by decide⟩,⟨72908, by decide⟩,⟨72909, by decide⟩,⟨72910, by decide⟩,⟨72911, by decide⟩,⟨72912, by decide⟩,⟨72913, by decide⟩,⟨72914, by decide⟩,⟨72915, by decide⟩,⟨72916, by decide⟩,⟨72917, by decide⟩,⟨72918, by decide⟩]
def part1 : List (Fin 77381) := [⟨72919, by decide⟩,⟨72920, by decide⟩,⟨72921, by decide⟩,⟨72922, by decide⟩,⟨72923, by decide⟩,⟨72924, by decide⟩,⟨72925, by decide⟩,⟨72926, by decide⟩,⟨72927, by decide⟩,⟨72928, by decide⟩,⟨72929, by decide⟩,⟨72930, by decide⟩,⟨72931, by decide⟩,⟨72932, by decide⟩,⟨72933, by decide⟩,⟨72934, by decide⟩]
def part2 : List (Fin 77381) := [⟨72935, by decide⟩,⟨72936, by decide⟩,⟨72937, by decide⟩,⟨72938, by decide⟩,⟨72939, by decide⟩,⟨72940, by decide⟩,⟨72941, by decide⟩,⟨72942, by decide⟩,⟨72943, by decide⟩,⟨72944, by decide⟩,⟨72945, by decide⟩,⟨72946, by decide⟩,⟨72947, by decide⟩,⟨72948, by decide⟩,⟨72949, by decide⟩,⟨72950, by decide⟩]
def part3 : List (Fin 77381) := [⟨72951, by decide⟩,⟨72952, by decide⟩,⟨72953, by decide⟩,⟨72954, by decide⟩,⟨72955, by decide⟩,⟨72956, by decide⟩,⟨72957, by decide⟩,⟨72958, by decide⟩,⟨72959, by decide⟩,⟨72960, by decide⟩,⟨72961, by decide⟩,⟨72962, by decide⟩,⟨72963, by decide⟩,⟨72964, by decide⟩,⟨72965, by decide⟩,⟨72966, by decide⟩]
def part4 : List (Fin 77381) := [⟨72967, by decide⟩,⟨72968, by decide⟩,⟨72969, by decide⟩,⟨72970, by decide⟩,⟨72971, by decide⟩,⟨72972, by decide⟩,⟨72973, by decide⟩,⟨72974, by decide⟩,⟨72975, by decide⟩,⟨72976, by decide⟩,⟨72977, by decide⟩,⟨72978, by decide⟩,⟨72979, by decide⟩,⟨72980, by decide⟩,⟨72981, by decide⟩,⟨72982, by decide⟩]
def part5 : List (Fin 77381) := [⟨72983, by decide⟩,⟨72984, by decide⟩,⟨72985, by decide⟩,⟨72986, by decide⟩,⟨72987, by decide⟩,⟨72988, by decide⟩,⟨72989, by decide⟩,⟨72990, by decide⟩,⟨72991, by decide⟩,⟨72992, by decide⟩,⟨72993, by decide⟩,⟨72994, by decide⟩,⟨72995, by decide⟩,⟨72996, by decide⟩,⟨72997, by decide⟩,⟨72998, by decide⟩]
def part6 : List (Fin 77381) := [⟨72999, by decide⟩,⟨73000, by decide⟩,⟨73001, by decide⟩,⟨73002, by decide⟩,⟨73003, by decide⟩,⟨73004, by decide⟩,⟨73005, by decide⟩,⟨73006, by decide⟩,⟨73007, by decide⟩,⟨73008, by decide⟩,⟨73009, by decide⟩,⟨73010, by decide⟩,⟨73011, by decide⟩,⟨73012, by decide⟩,⟨73013, by decide⟩,⟨73014, by decide⟩]
def part7 : List (Fin 77381) := [⟨73015, by decide⟩,⟨73016, by decide⟩,⟨73017, by decide⟩,⟨73018, by decide⟩,⟨73019, by decide⟩,⟨73020, by decide⟩,⟨73021, by decide⟩,⟨73022, by decide⟩,⟨73023, by decide⟩,⟨73024, by decide⟩,⟨73025, by decide⟩,⟨73026, by decide⟩,⟨73027, by decide⟩,⟨73028, by decide⟩,⟨73029, by decide⟩,⟨73030, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72903 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72903 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_72903
