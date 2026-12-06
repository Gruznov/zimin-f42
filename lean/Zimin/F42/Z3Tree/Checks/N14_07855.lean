import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07855`: IDs 7855 … 7982

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7855 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07855
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7855, by decide⟩,⟨7856, by decide⟩,⟨7857, by decide⟩,⟨7858, by decide⟩,⟨7859, by decide⟩,⟨7860, by decide⟩,⟨7861, by decide⟩,⟨7862, by decide⟩,⟨7863, by decide⟩,⟨7864, by decide⟩,⟨7865, by decide⟩,⟨7866, by decide⟩,⟨7867, by decide⟩,⟨7868, by decide⟩,⟨7869, by decide⟩,⟨7870, by decide⟩]
def part1 : List (Fin 77381) := [⟨7871, by decide⟩,⟨7872, by decide⟩,⟨7873, by decide⟩,⟨7874, by decide⟩,⟨7875, by decide⟩,⟨7876, by decide⟩,⟨7877, by decide⟩,⟨7878, by decide⟩,⟨7879, by decide⟩,⟨7880, by decide⟩,⟨7881, by decide⟩,⟨7882, by decide⟩,⟨7883, by decide⟩,⟨7884, by decide⟩,⟨7885, by decide⟩,⟨7886, by decide⟩]
def part2 : List (Fin 77381) := [⟨7887, by decide⟩,⟨7888, by decide⟩,⟨7889, by decide⟩,⟨7890, by decide⟩,⟨7891, by decide⟩,⟨7892, by decide⟩,⟨7893, by decide⟩,⟨7894, by decide⟩,⟨7895, by decide⟩,⟨7896, by decide⟩,⟨7897, by decide⟩,⟨7898, by decide⟩,⟨7899, by decide⟩,⟨7900, by decide⟩,⟨7901, by decide⟩,⟨7902, by decide⟩]
def part3 : List (Fin 77381) := [⟨7903, by decide⟩,⟨7904, by decide⟩,⟨7905, by decide⟩,⟨7906, by decide⟩,⟨7907, by decide⟩,⟨7908, by decide⟩,⟨7909, by decide⟩,⟨7910, by decide⟩,⟨7911, by decide⟩,⟨7912, by decide⟩,⟨7913, by decide⟩,⟨7914, by decide⟩,⟨7915, by decide⟩,⟨7916, by decide⟩,⟨7917, by decide⟩,⟨7918, by decide⟩]
def part4 : List (Fin 77381) := [⟨7919, by decide⟩,⟨7920, by decide⟩,⟨7921, by decide⟩,⟨7922, by decide⟩,⟨7923, by decide⟩,⟨7924, by decide⟩,⟨7925, by decide⟩,⟨7926, by decide⟩,⟨7927, by decide⟩,⟨7928, by decide⟩,⟨7929, by decide⟩,⟨7930, by decide⟩,⟨7931, by decide⟩,⟨7932, by decide⟩,⟨7933, by decide⟩,⟨7934, by decide⟩]
def part5 : List (Fin 77381) := [⟨7935, by decide⟩,⟨7936, by decide⟩,⟨7937, by decide⟩,⟨7938, by decide⟩,⟨7939, by decide⟩,⟨7940, by decide⟩,⟨7941, by decide⟩,⟨7942, by decide⟩,⟨7943, by decide⟩,⟨7944, by decide⟩,⟨7945, by decide⟩,⟨7946, by decide⟩,⟨7947, by decide⟩,⟨7948, by decide⟩,⟨7949, by decide⟩,⟨7950, by decide⟩]
def part6 : List (Fin 77381) := [⟨7951, by decide⟩,⟨7952, by decide⟩,⟨7953, by decide⟩,⟨7954, by decide⟩,⟨7955, by decide⟩,⟨7956, by decide⟩,⟨7957, by decide⟩,⟨7958, by decide⟩,⟨7959, by decide⟩,⟨7960, by decide⟩,⟨7961, by decide⟩,⟨7962, by decide⟩,⟨7963, by decide⟩,⟨7964, by decide⟩,⟨7965, by decide⟩,⟨7966, by decide⟩]
def part7 : List (Fin 77381) := [⟨7967, by decide⟩,⟨7968, by decide⟩,⟨7969, by decide⟩,⟨7970, by decide⟩,⟨7971, by decide⟩,⟨7972, by decide⟩,⟨7973, by decide⟩,⟨7974, by decide⟩,⟨7975, by decide⟩,⟨7976, by decide⟩,⟨7977, by decide⟩,⟨7978, by decide⟩,⟨7979, by decide⟩,⟨7980, by decide⟩,⟨7981, by decide⟩,⟨7982, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7855 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7855 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07855
