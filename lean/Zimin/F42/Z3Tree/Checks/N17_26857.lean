import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26857`: IDs 26857 … 26984

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26857 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26857
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26857, by decide⟩,⟨26858, by decide⟩,⟨26859, by decide⟩,⟨26860, by decide⟩,⟨26861, by decide⟩,⟨26862, by decide⟩,⟨26863, by decide⟩,⟨26864, by decide⟩,⟨26865, by decide⟩,⟨26866, by decide⟩,⟨26867, by decide⟩,⟨26868, by decide⟩,⟨26869, by decide⟩,⟨26870, by decide⟩,⟨26871, by decide⟩,⟨26872, by decide⟩]
def part1 : List (Fin 77381) := [⟨26873, by decide⟩,⟨26874, by decide⟩,⟨26875, by decide⟩,⟨26876, by decide⟩,⟨26877, by decide⟩,⟨26878, by decide⟩,⟨26879, by decide⟩,⟨26880, by decide⟩,⟨26881, by decide⟩,⟨26882, by decide⟩,⟨26883, by decide⟩,⟨26884, by decide⟩,⟨26885, by decide⟩,⟨26886, by decide⟩,⟨26887, by decide⟩,⟨26888, by decide⟩]
def part2 : List (Fin 77381) := [⟨26889, by decide⟩,⟨26890, by decide⟩,⟨26891, by decide⟩,⟨26892, by decide⟩,⟨26893, by decide⟩,⟨26894, by decide⟩,⟨26895, by decide⟩,⟨26896, by decide⟩,⟨26897, by decide⟩,⟨26898, by decide⟩,⟨26899, by decide⟩,⟨26900, by decide⟩,⟨26901, by decide⟩,⟨26902, by decide⟩,⟨26903, by decide⟩,⟨26904, by decide⟩]
def part3 : List (Fin 77381) := [⟨26905, by decide⟩,⟨26906, by decide⟩,⟨26907, by decide⟩,⟨26908, by decide⟩,⟨26909, by decide⟩,⟨26910, by decide⟩,⟨26911, by decide⟩,⟨26912, by decide⟩,⟨26913, by decide⟩,⟨26914, by decide⟩,⟨26915, by decide⟩,⟨26916, by decide⟩,⟨26917, by decide⟩,⟨26918, by decide⟩,⟨26919, by decide⟩,⟨26920, by decide⟩]
def part4 : List (Fin 77381) := [⟨26921, by decide⟩,⟨26922, by decide⟩,⟨26923, by decide⟩,⟨26924, by decide⟩,⟨26925, by decide⟩,⟨26926, by decide⟩,⟨26927, by decide⟩,⟨26928, by decide⟩,⟨26929, by decide⟩,⟨26930, by decide⟩,⟨26931, by decide⟩,⟨26932, by decide⟩,⟨26933, by decide⟩,⟨26934, by decide⟩,⟨26935, by decide⟩,⟨26936, by decide⟩]
def part5 : List (Fin 77381) := [⟨26937, by decide⟩,⟨26938, by decide⟩,⟨26939, by decide⟩,⟨26940, by decide⟩,⟨26941, by decide⟩,⟨26942, by decide⟩,⟨26943, by decide⟩,⟨26944, by decide⟩,⟨26945, by decide⟩,⟨26946, by decide⟩,⟨26947, by decide⟩,⟨26948, by decide⟩,⟨26949, by decide⟩,⟨26950, by decide⟩,⟨26951, by decide⟩,⟨26952, by decide⟩]
def part6 : List (Fin 77381) := [⟨26953, by decide⟩,⟨26954, by decide⟩,⟨26955, by decide⟩,⟨26956, by decide⟩,⟨26957, by decide⟩,⟨26958, by decide⟩,⟨26959, by decide⟩,⟨26960, by decide⟩,⟨26961, by decide⟩,⟨26962, by decide⟩,⟨26963, by decide⟩,⟨26964, by decide⟩,⟨26965, by decide⟩,⟨26966, by decide⟩,⟨26967, by decide⟩,⟨26968, by decide⟩]
def part7 : List (Fin 77381) := [⟨26969, by decide⟩,⟨26970, by decide⟩,⟨26971, by decide⟩,⟨26972, by decide⟩,⟨26973, by decide⟩,⟨26974, by decide⟩,⟨26975, by decide⟩,⟨26976, by decide⟩,⟨26977, by decide⟩,⟨26978, by decide⟩,⟨26979, by decide⟩,⟨26980, by decide⟩,⟨26981, by decide⟩,⟨26982, by decide⟩,⟨26983, by decide⟩,⟨26984, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26857 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26857 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26857
