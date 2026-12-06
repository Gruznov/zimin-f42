import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25833`: IDs 25833 … 25960

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25833 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25833
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25833, by decide⟩,⟨25834, by decide⟩,⟨25835, by decide⟩,⟨25836, by decide⟩,⟨25837, by decide⟩,⟨25838, by decide⟩,⟨25839, by decide⟩,⟨25840, by decide⟩,⟨25841, by decide⟩,⟨25842, by decide⟩,⟨25843, by decide⟩,⟨25844, by decide⟩,⟨25845, by decide⟩,⟨25846, by decide⟩,⟨25847, by decide⟩,⟨25848, by decide⟩]
def part1 : List (Fin 77381) := [⟨25849, by decide⟩,⟨25850, by decide⟩,⟨25851, by decide⟩,⟨25852, by decide⟩,⟨25853, by decide⟩,⟨25854, by decide⟩,⟨25855, by decide⟩,⟨25856, by decide⟩,⟨25857, by decide⟩,⟨25858, by decide⟩,⟨25859, by decide⟩,⟨25860, by decide⟩,⟨25861, by decide⟩,⟨25862, by decide⟩,⟨25863, by decide⟩,⟨25864, by decide⟩]
def part2 : List (Fin 77381) := [⟨25865, by decide⟩,⟨25866, by decide⟩,⟨25867, by decide⟩,⟨25868, by decide⟩,⟨25869, by decide⟩,⟨25870, by decide⟩,⟨25871, by decide⟩,⟨25872, by decide⟩,⟨25873, by decide⟩,⟨25874, by decide⟩,⟨25875, by decide⟩,⟨25876, by decide⟩,⟨25877, by decide⟩,⟨25878, by decide⟩,⟨25879, by decide⟩,⟨25880, by decide⟩]
def part3 : List (Fin 77381) := [⟨25881, by decide⟩,⟨25882, by decide⟩,⟨25883, by decide⟩,⟨25884, by decide⟩,⟨25885, by decide⟩,⟨25886, by decide⟩,⟨25887, by decide⟩,⟨25888, by decide⟩,⟨25889, by decide⟩,⟨25890, by decide⟩,⟨25891, by decide⟩,⟨25892, by decide⟩,⟨25893, by decide⟩,⟨25894, by decide⟩,⟨25895, by decide⟩,⟨25896, by decide⟩]
def part4 : List (Fin 77381) := [⟨25897, by decide⟩,⟨25898, by decide⟩,⟨25899, by decide⟩,⟨25900, by decide⟩,⟨25901, by decide⟩,⟨25902, by decide⟩,⟨25903, by decide⟩,⟨25904, by decide⟩,⟨25905, by decide⟩,⟨25906, by decide⟩,⟨25907, by decide⟩,⟨25908, by decide⟩,⟨25909, by decide⟩,⟨25910, by decide⟩,⟨25911, by decide⟩,⟨25912, by decide⟩]
def part5 : List (Fin 77381) := [⟨25913, by decide⟩,⟨25914, by decide⟩,⟨25915, by decide⟩,⟨25916, by decide⟩,⟨25917, by decide⟩,⟨25918, by decide⟩,⟨25919, by decide⟩,⟨25920, by decide⟩,⟨25921, by decide⟩,⟨25922, by decide⟩,⟨25923, by decide⟩,⟨25924, by decide⟩,⟨25925, by decide⟩,⟨25926, by decide⟩,⟨25927, by decide⟩,⟨25928, by decide⟩]
def part6 : List (Fin 77381) := [⟨25929, by decide⟩,⟨25930, by decide⟩,⟨25931, by decide⟩,⟨25932, by decide⟩,⟨25933, by decide⟩,⟨25934, by decide⟩,⟨25935, by decide⟩,⟨25936, by decide⟩,⟨25937, by decide⟩,⟨25938, by decide⟩,⟨25939, by decide⟩,⟨25940, by decide⟩,⟨25941, by decide⟩,⟨25942, by decide⟩,⟨25943, by decide⟩,⟨25944, by decide⟩]
def part7 : List (Fin 77381) := [⟨25945, by decide⟩,⟨25946, by decide⟩,⟨25947, by decide⟩,⟨25948, by decide⟩,⟨25949, by decide⟩,⟨25950, by decide⟩,⟨25951, by decide⟩,⟨25952, by decide⟩,⟨25953, by decide⟩,⟨25954, by decide⟩,⟨25955, by decide⟩,⟨25956, by decide⟩,⟨25957, by decide⟩,⟨25958, by decide⟩,⟨25959, by decide⟩,⟨25960, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25833 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25833 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25833
