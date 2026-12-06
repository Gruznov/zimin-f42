import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69851`: IDs 69851 … 69978

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69851 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69851
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69851, by decide⟩,⟨69852, by decide⟩,⟨69853, by decide⟩,⟨69854, by decide⟩,⟨69855, by decide⟩,⟨69856, by decide⟩,⟨69857, by decide⟩,⟨69858, by decide⟩,⟨69859, by decide⟩,⟨69860, by decide⟩,⟨69861, by decide⟩,⟨69862, by decide⟩,⟨69863, by decide⟩,⟨69864, by decide⟩,⟨69865, by decide⟩,⟨69866, by decide⟩]
def part1 : List (Fin 77381) := [⟨69867, by decide⟩,⟨69868, by decide⟩,⟨69869, by decide⟩,⟨69870, by decide⟩,⟨69871, by decide⟩,⟨69872, by decide⟩,⟨69873, by decide⟩,⟨69874, by decide⟩,⟨69875, by decide⟩,⟨69876, by decide⟩,⟨69877, by decide⟩,⟨69878, by decide⟩,⟨69879, by decide⟩,⟨69880, by decide⟩,⟨69881, by decide⟩,⟨69882, by decide⟩]
def part2 : List (Fin 77381) := [⟨69883, by decide⟩,⟨69884, by decide⟩,⟨69885, by decide⟩,⟨69886, by decide⟩,⟨69887, by decide⟩,⟨69888, by decide⟩,⟨69889, by decide⟩,⟨69890, by decide⟩,⟨69891, by decide⟩,⟨69892, by decide⟩,⟨69893, by decide⟩,⟨69894, by decide⟩,⟨69895, by decide⟩,⟨69896, by decide⟩,⟨69897, by decide⟩,⟨69898, by decide⟩]
def part3 : List (Fin 77381) := [⟨69899, by decide⟩,⟨69900, by decide⟩,⟨69901, by decide⟩,⟨69902, by decide⟩,⟨69903, by decide⟩,⟨69904, by decide⟩,⟨69905, by decide⟩,⟨69906, by decide⟩,⟨69907, by decide⟩,⟨69908, by decide⟩,⟨69909, by decide⟩,⟨69910, by decide⟩,⟨69911, by decide⟩,⟨69912, by decide⟩,⟨69913, by decide⟩,⟨69914, by decide⟩]
def part4 : List (Fin 77381) := [⟨69915, by decide⟩,⟨69916, by decide⟩,⟨69917, by decide⟩,⟨69918, by decide⟩,⟨69919, by decide⟩,⟨69920, by decide⟩,⟨69921, by decide⟩,⟨69922, by decide⟩,⟨69923, by decide⟩,⟨69924, by decide⟩,⟨69925, by decide⟩,⟨69926, by decide⟩,⟨69927, by decide⟩,⟨69928, by decide⟩,⟨69929, by decide⟩,⟨69930, by decide⟩]
def part5 : List (Fin 77381) := [⟨69931, by decide⟩,⟨69932, by decide⟩,⟨69933, by decide⟩,⟨69934, by decide⟩,⟨69935, by decide⟩,⟨69936, by decide⟩,⟨69937, by decide⟩,⟨69938, by decide⟩,⟨69939, by decide⟩,⟨69940, by decide⟩,⟨69941, by decide⟩,⟨69942, by decide⟩,⟨69943, by decide⟩,⟨69944, by decide⟩,⟨69945, by decide⟩,⟨69946, by decide⟩]
def part6 : List (Fin 77381) := [⟨69947, by decide⟩,⟨69948, by decide⟩,⟨69949, by decide⟩,⟨69950, by decide⟩,⟨69951, by decide⟩,⟨69952, by decide⟩,⟨69953, by decide⟩,⟨69954, by decide⟩,⟨69955, by decide⟩,⟨69956, by decide⟩,⟨69957, by decide⟩,⟨69958, by decide⟩,⟨69959, by decide⟩,⟨69960, by decide⟩,⟨69961, by decide⟩,⟨69962, by decide⟩]
def part7 : List (Fin 77381) := [⟨69963, by decide⟩,⟨69964, by decide⟩,⟨69965, by decide⟩,⟨69966, by decide⟩,⟨69967, by decide⟩,⟨69968, by decide⟩,⟨69969, by decide⟩,⟨69970, by decide⟩,⟨69971, by decide⟩,⟨69972, by decide⟩,⟨69973, by decide⟩,⟨69974, by decide⟩,⟨69975, by decide⟩,⟨69976, by decide⟩,⟨69977, by decide⟩,⟨69978, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69851 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69851 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69851
