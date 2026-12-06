import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60827`: IDs 60827 … 60954

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60827 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60827
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60827, by decide⟩,⟨60828, by decide⟩,⟨60829, by decide⟩,⟨60830, by decide⟩,⟨60831, by decide⟩,⟨60832, by decide⟩,⟨60833, by decide⟩,⟨60834, by decide⟩,⟨60835, by decide⟩,⟨60836, by decide⟩,⟨60837, by decide⟩,⟨60838, by decide⟩,⟨60839, by decide⟩,⟨60840, by decide⟩,⟨60841, by decide⟩,⟨60842, by decide⟩]
def part1 : List (Fin 77381) := [⟨60843, by decide⟩,⟨60844, by decide⟩,⟨60845, by decide⟩,⟨60846, by decide⟩,⟨60847, by decide⟩,⟨60848, by decide⟩,⟨60849, by decide⟩,⟨60850, by decide⟩,⟨60851, by decide⟩,⟨60852, by decide⟩,⟨60853, by decide⟩,⟨60854, by decide⟩,⟨60855, by decide⟩,⟨60856, by decide⟩,⟨60857, by decide⟩,⟨60858, by decide⟩]
def part2 : List (Fin 77381) := [⟨60859, by decide⟩,⟨60860, by decide⟩,⟨60861, by decide⟩,⟨60862, by decide⟩,⟨60863, by decide⟩,⟨60864, by decide⟩,⟨60865, by decide⟩,⟨60866, by decide⟩,⟨60867, by decide⟩,⟨60868, by decide⟩,⟨60869, by decide⟩,⟨60870, by decide⟩,⟨60871, by decide⟩,⟨60872, by decide⟩,⟨60873, by decide⟩,⟨60874, by decide⟩]
def part3 : List (Fin 77381) := [⟨60875, by decide⟩,⟨60876, by decide⟩,⟨60877, by decide⟩,⟨60878, by decide⟩,⟨60879, by decide⟩,⟨60880, by decide⟩,⟨60881, by decide⟩,⟨60882, by decide⟩,⟨60883, by decide⟩,⟨60884, by decide⟩,⟨60885, by decide⟩,⟨60886, by decide⟩,⟨60887, by decide⟩,⟨60888, by decide⟩,⟨60889, by decide⟩,⟨60890, by decide⟩]
def part4 : List (Fin 77381) := [⟨60891, by decide⟩,⟨60892, by decide⟩,⟨60893, by decide⟩,⟨60894, by decide⟩,⟨60895, by decide⟩,⟨60896, by decide⟩,⟨60897, by decide⟩,⟨60898, by decide⟩,⟨60899, by decide⟩,⟨60900, by decide⟩,⟨60901, by decide⟩,⟨60902, by decide⟩,⟨60903, by decide⟩,⟨60904, by decide⟩,⟨60905, by decide⟩,⟨60906, by decide⟩]
def part5 : List (Fin 77381) := [⟨60907, by decide⟩,⟨60908, by decide⟩,⟨60909, by decide⟩,⟨60910, by decide⟩,⟨60911, by decide⟩,⟨60912, by decide⟩,⟨60913, by decide⟩,⟨60914, by decide⟩,⟨60915, by decide⟩,⟨60916, by decide⟩,⟨60917, by decide⟩,⟨60918, by decide⟩,⟨60919, by decide⟩,⟨60920, by decide⟩,⟨60921, by decide⟩,⟨60922, by decide⟩]
def part6 : List (Fin 77381) := [⟨60923, by decide⟩,⟨60924, by decide⟩,⟨60925, by decide⟩,⟨60926, by decide⟩,⟨60927, by decide⟩,⟨60928, by decide⟩,⟨60929, by decide⟩,⟨60930, by decide⟩,⟨60931, by decide⟩,⟨60932, by decide⟩,⟨60933, by decide⟩,⟨60934, by decide⟩,⟨60935, by decide⟩,⟨60936, by decide⟩,⟨60937, by decide⟩,⟨60938, by decide⟩]
def part7 : List (Fin 77381) := [⟨60939, by decide⟩,⟨60940, by decide⟩,⟨60941, by decide⟩,⟨60942, by decide⟩,⟨60943, by decide⟩,⟨60944, by decide⟩,⟨60945, by decide⟩,⟨60946, by decide⟩,⟨60947, by decide⟩,⟨60948, by decide⟩,⟨60949, by decide⟩,⟨60950, by decide⟩,⟨60951, by decide⟩,⟨60952, by decide⟩,⟨60953, by decide⟩,⟨60954, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60827 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60827 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60827
