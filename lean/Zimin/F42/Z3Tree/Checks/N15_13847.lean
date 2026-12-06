import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13847`: IDs 13847 … 13974

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13847 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13847
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13847, by decide⟩,⟨13848, by decide⟩,⟨13849, by decide⟩,⟨13850, by decide⟩,⟨13851, by decide⟩,⟨13852, by decide⟩,⟨13853, by decide⟩,⟨13854, by decide⟩,⟨13855, by decide⟩,⟨13856, by decide⟩,⟨13857, by decide⟩,⟨13858, by decide⟩,⟨13859, by decide⟩,⟨13860, by decide⟩,⟨13861, by decide⟩,⟨13862, by decide⟩]
def part1 : List (Fin 77381) := [⟨13863, by decide⟩,⟨13864, by decide⟩,⟨13865, by decide⟩,⟨13866, by decide⟩,⟨13867, by decide⟩,⟨13868, by decide⟩,⟨13869, by decide⟩,⟨13870, by decide⟩,⟨13871, by decide⟩,⟨13872, by decide⟩,⟨13873, by decide⟩,⟨13874, by decide⟩,⟨13875, by decide⟩,⟨13876, by decide⟩,⟨13877, by decide⟩,⟨13878, by decide⟩]
def part2 : List (Fin 77381) := [⟨13879, by decide⟩,⟨13880, by decide⟩,⟨13881, by decide⟩,⟨13882, by decide⟩,⟨13883, by decide⟩,⟨13884, by decide⟩,⟨13885, by decide⟩,⟨13886, by decide⟩,⟨13887, by decide⟩,⟨13888, by decide⟩,⟨13889, by decide⟩,⟨13890, by decide⟩,⟨13891, by decide⟩,⟨13892, by decide⟩,⟨13893, by decide⟩,⟨13894, by decide⟩]
def part3 : List (Fin 77381) := [⟨13895, by decide⟩,⟨13896, by decide⟩,⟨13897, by decide⟩,⟨13898, by decide⟩,⟨13899, by decide⟩,⟨13900, by decide⟩,⟨13901, by decide⟩,⟨13902, by decide⟩,⟨13903, by decide⟩,⟨13904, by decide⟩,⟨13905, by decide⟩,⟨13906, by decide⟩,⟨13907, by decide⟩,⟨13908, by decide⟩,⟨13909, by decide⟩,⟨13910, by decide⟩]
def part4 : List (Fin 77381) := [⟨13911, by decide⟩,⟨13912, by decide⟩,⟨13913, by decide⟩,⟨13914, by decide⟩,⟨13915, by decide⟩,⟨13916, by decide⟩,⟨13917, by decide⟩,⟨13918, by decide⟩,⟨13919, by decide⟩,⟨13920, by decide⟩,⟨13921, by decide⟩,⟨13922, by decide⟩,⟨13923, by decide⟩,⟨13924, by decide⟩,⟨13925, by decide⟩,⟨13926, by decide⟩]
def part5 : List (Fin 77381) := [⟨13927, by decide⟩,⟨13928, by decide⟩,⟨13929, by decide⟩,⟨13930, by decide⟩,⟨13931, by decide⟩,⟨13932, by decide⟩,⟨13933, by decide⟩,⟨13934, by decide⟩,⟨13935, by decide⟩,⟨13936, by decide⟩,⟨13937, by decide⟩,⟨13938, by decide⟩,⟨13939, by decide⟩,⟨13940, by decide⟩,⟨13941, by decide⟩,⟨13942, by decide⟩]
def part6 : List (Fin 77381) := [⟨13943, by decide⟩,⟨13944, by decide⟩,⟨13945, by decide⟩,⟨13946, by decide⟩,⟨13947, by decide⟩,⟨13948, by decide⟩,⟨13949, by decide⟩,⟨13950, by decide⟩,⟨13951, by decide⟩,⟨13952, by decide⟩,⟨13953, by decide⟩,⟨13954, by decide⟩,⟨13955, by decide⟩,⟨13956, by decide⟩,⟨13957, by decide⟩,⟨13958, by decide⟩]
def part7 : List (Fin 77381) := [⟨13959, by decide⟩,⟨13960, by decide⟩,⟨13961, by decide⟩,⟨13962, by decide⟩,⟨13963, by decide⟩,⟨13964, by decide⟩,⟨13965, by decide⟩,⟨13966, by decide⟩,⟨13967, by decide⟩,⟨13968, by decide⟩,⟨13969, by decide⟩,⟨13970, by decide⟩,⟨13971, by decide⟩,⟨13972, by decide⟩,⟨13973, by decide⟩,⟨13974, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13847 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13847 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13847
