import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45859`: IDs 45859 … 45986

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45859 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45859
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45859, by decide⟩,⟨45860, by decide⟩,⟨45861, by decide⟩,⟨45862, by decide⟩,⟨45863, by decide⟩,⟨45864, by decide⟩,⟨45865, by decide⟩,⟨45866, by decide⟩,⟨45867, by decide⟩,⟨45868, by decide⟩,⟨45869, by decide⟩,⟨45870, by decide⟩,⟨45871, by decide⟩,⟨45872, by decide⟩,⟨45873, by decide⟩,⟨45874, by decide⟩]
def part1 : List (Fin 77381) := [⟨45875, by decide⟩,⟨45876, by decide⟩,⟨45877, by decide⟩,⟨45878, by decide⟩,⟨45879, by decide⟩,⟨45880, by decide⟩,⟨45881, by decide⟩,⟨45882, by decide⟩,⟨45883, by decide⟩,⟨45884, by decide⟩,⟨45885, by decide⟩,⟨45886, by decide⟩,⟨45887, by decide⟩,⟨45888, by decide⟩,⟨45889, by decide⟩,⟨45890, by decide⟩]
def part2 : List (Fin 77381) := [⟨45891, by decide⟩,⟨45892, by decide⟩,⟨45893, by decide⟩,⟨45894, by decide⟩,⟨45895, by decide⟩,⟨45896, by decide⟩,⟨45897, by decide⟩,⟨45898, by decide⟩,⟨45899, by decide⟩,⟨45900, by decide⟩,⟨45901, by decide⟩,⟨45902, by decide⟩,⟨45903, by decide⟩,⟨45904, by decide⟩,⟨45905, by decide⟩,⟨45906, by decide⟩]
def part3 : List (Fin 77381) := [⟨45907, by decide⟩,⟨45908, by decide⟩,⟨45909, by decide⟩,⟨45910, by decide⟩,⟨45911, by decide⟩,⟨45912, by decide⟩,⟨45913, by decide⟩,⟨45914, by decide⟩,⟨45915, by decide⟩,⟨45916, by decide⟩,⟨45917, by decide⟩,⟨45918, by decide⟩,⟨45919, by decide⟩,⟨45920, by decide⟩,⟨45921, by decide⟩,⟨45922, by decide⟩]
def part4 : List (Fin 77381) := [⟨45923, by decide⟩,⟨45924, by decide⟩,⟨45925, by decide⟩,⟨45926, by decide⟩,⟨45927, by decide⟩,⟨45928, by decide⟩,⟨45929, by decide⟩,⟨45930, by decide⟩,⟨45931, by decide⟩,⟨45932, by decide⟩,⟨45933, by decide⟩,⟨45934, by decide⟩,⟨45935, by decide⟩,⟨45936, by decide⟩,⟨45937, by decide⟩,⟨45938, by decide⟩]
def part5 : List (Fin 77381) := [⟨45939, by decide⟩,⟨45940, by decide⟩,⟨45941, by decide⟩,⟨45942, by decide⟩,⟨45943, by decide⟩,⟨45944, by decide⟩,⟨45945, by decide⟩,⟨45946, by decide⟩,⟨45947, by decide⟩,⟨45948, by decide⟩,⟨45949, by decide⟩,⟨45950, by decide⟩,⟨45951, by decide⟩,⟨45952, by decide⟩,⟨45953, by decide⟩,⟨45954, by decide⟩]
def part6 : List (Fin 77381) := [⟨45955, by decide⟩,⟨45956, by decide⟩,⟨45957, by decide⟩,⟨45958, by decide⟩,⟨45959, by decide⟩,⟨45960, by decide⟩,⟨45961, by decide⟩,⟨45962, by decide⟩,⟨45963, by decide⟩,⟨45964, by decide⟩,⟨45965, by decide⟩,⟨45966, by decide⟩,⟨45967, by decide⟩,⟨45968, by decide⟩,⟨45969, by decide⟩,⟨45970, by decide⟩]
def part7 : List (Fin 77381) := [⟨45971, by decide⟩,⟨45972, by decide⟩,⟨45973, by decide⟩,⟨45974, by decide⟩,⟨45975, by decide⟩,⟨45976, by decide⟩,⟨45977, by decide⟩,⟨45978, by decide⟩,⟨45979, by decide⟩,⟨45980, by decide⟩,⟨45981, by decide⟩,⟨45982, by decide⟩,⟨45983, by decide⟩,⟨45984, by decide⟩,⟨45985, by decide⟩,⟨45986, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45859 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45859 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45859
