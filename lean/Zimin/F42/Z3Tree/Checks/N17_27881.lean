import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27881`: IDs 27881 … 28008

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27881 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27881
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27881, by decide⟩,⟨27882, by decide⟩,⟨27883, by decide⟩,⟨27884, by decide⟩,⟨27885, by decide⟩,⟨27886, by decide⟩,⟨27887, by decide⟩,⟨27888, by decide⟩,⟨27889, by decide⟩,⟨27890, by decide⟩,⟨27891, by decide⟩,⟨27892, by decide⟩,⟨27893, by decide⟩,⟨27894, by decide⟩,⟨27895, by decide⟩,⟨27896, by decide⟩]
def part1 : List (Fin 77381) := [⟨27897, by decide⟩,⟨27898, by decide⟩,⟨27899, by decide⟩,⟨27900, by decide⟩,⟨27901, by decide⟩,⟨27902, by decide⟩,⟨27903, by decide⟩,⟨27904, by decide⟩,⟨27905, by decide⟩,⟨27906, by decide⟩,⟨27907, by decide⟩,⟨27908, by decide⟩,⟨27909, by decide⟩,⟨27910, by decide⟩,⟨27911, by decide⟩,⟨27912, by decide⟩]
def part2 : List (Fin 77381) := [⟨27913, by decide⟩,⟨27914, by decide⟩,⟨27915, by decide⟩,⟨27916, by decide⟩,⟨27917, by decide⟩,⟨27918, by decide⟩,⟨27919, by decide⟩,⟨27920, by decide⟩,⟨27921, by decide⟩,⟨27922, by decide⟩,⟨27923, by decide⟩,⟨27924, by decide⟩,⟨27925, by decide⟩,⟨27926, by decide⟩,⟨27927, by decide⟩,⟨27928, by decide⟩]
def part3 : List (Fin 77381) := [⟨27929, by decide⟩,⟨27930, by decide⟩,⟨27931, by decide⟩,⟨27932, by decide⟩,⟨27933, by decide⟩,⟨27934, by decide⟩,⟨27935, by decide⟩,⟨27936, by decide⟩,⟨27937, by decide⟩,⟨27938, by decide⟩,⟨27939, by decide⟩,⟨27940, by decide⟩,⟨27941, by decide⟩,⟨27942, by decide⟩,⟨27943, by decide⟩,⟨27944, by decide⟩]
def part4 : List (Fin 77381) := [⟨27945, by decide⟩,⟨27946, by decide⟩,⟨27947, by decide⟩,⟨27948, by decide⟩,⟨27949, by decide⟩,⟨27950, by decide⟩,⟨27951, by decide⟩,⟨27952, by decide⟩,⟨27953, by decide⟩,⟨27954, by decide⟩,⟨27955, by decide⟩,⟨27956, by decide⟩,⟨27957, by decide⟩,⟨27958, by decide⟩,⟨27959, by decide⟩,⟨27960, by decide⟩]
def part5 : List (Fin 77381) := [⟨27961, by decide⟩,⟨27962, by decide⟩,⟨27963, by decide⟩,⟨27964, by decide⟩,⟨27965, by decide⟩,⟨27966, by decide⟩,⟨27967, by decide⟩,⟨27968, by decide⟩,⟨27969, by decide⟩,⟨27970, by decide⟩,⟨27971, by decide⟩,⟨27972, by decide⟩,⟨27973, by decide⟩,⟨27974, by decide⟩,⟨27975, by decide⟩,⟨27976, by decide⟩]
def part6 : List (Fin 77381) := [⟨27977, by decide⟩,⟨27978, by decide⟩,⟨27979, by decide⟩,⟨27980, by decide⟩,⟨27981, by decide⟩,⟨27982, by decide⟩,⟨27983, by decide⟩,⟨27984, by decide⟩,⟨27985, by decide⟩,⟨27986, by decide⟩,⟨27987, by decide⟩,⟨27988, by decide⟩,⟨27989, by decide⟩,⟨27990, by decide⟩,⟨27991, by decide⟩,⟨27992, by decide⟩]
def part7 : List (Fin 77381) := [⟨27993, by decide⟩,⟨27994, by decide⟩,⟨27995, by decide⟩,⟨27996, by decide⟩,⟨27997, by decide⟩,⟨27998, by decide⟩,⟨27999, by decide⟩,⟨28000, by decide⟩,⟨28001, by decide⟩,⟨28002, by decide⟩,⟨28003, by decide⟩,⟨28004, by decide⟩,⟨28005, by decide⟩,⟨28006, by decide⟩,⟨28007, by decide⟩,⟨28008, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27881 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27881 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27881
