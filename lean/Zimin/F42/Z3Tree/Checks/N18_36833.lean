import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36833`: IDs 36833 … 36960

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36833 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36833
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36833, by decide⟩,⟨36834, by decide⟩,⟨36835, by decide⟩,⟨36836, by decide⟩,⟨36837, by decide⟩,⟨36838, by decide⟩,⟨36839, by decide⟩,⟨36840, by decide⟩,⟨36841, by decide⟩,⟨36842, by decide⟩,⟨36843, by decide⟩,⟨36844, by decide⟩,⟨36845, by decide⟩,⟨36846, by decide⟩,⟨36847, by decide⟩,⟨36848, by decide⟩]
def part1 : List (Fin 77381) := [⟨36849, by decide⟩,⟨36850, by decide⟩,⟨36851, by decide⟩,⟨36852, by decide⟩,⟨36853, by decide⟩,⟨36854, by decide⟩,⟨36855, by decide⟩,⟨36856, by decide⟩,⟨36857, by decide⟩,⟨36858, by decide⟩,⟨36859, by decide⟩,⟨36860, by decide⟩,⟨36861, by decide⟩,⟨36862, by decide⟩,⟨36863, by decide⟩,⟨36864, by decide⟩]
def part2 : List (Fin 77381) := [⟨36865, by decide⟩,⟨36866, by decide⟩,⟨36867, by decide⟩,⟨36868, by decide⟩,⟨36869, by decide⟩,⟨36870, by decide⟩,⟨36871, by decide⟩,⟨36872, by decide⟩,⟨36873, by decide⟩,⟨36874, by decide⟩,⟨36875, by decide⟩,⟨36876, by decide⟩,⟨36877, by decide⟩,⟨36878, by decide⟩,⟨36879, by decide⟩,⟨36880, by decide⟩]
def part3 : List (Fin 77381) := [⟨36881, by decide⟩,⟨36882, by decide⟩,⟨36883, by decide⟩,⟨36884, by decide⟩,⟨36885, by decide⟩,⟨36886, by decide⟩,⟨36887, by decide⟩,⟨36888, by decide⟩,⟨36889, by decide⟩,⟨36890, by decide⟩,⟨36891, by decide⟩,⟨36892, by decide⟩,⟨36893, by decide⟩,⟨36894, by decide⟩,⟨36895, by decide⟩,⟨36896, by decide⟩]
def part4 : List (Fin 77381) := [⟨36897, by decide⟩,⟨36898, by decide⟩,⟨36899, by decide⟩,⟨36900, by decide⟩,⟨36901, by decide⟩,⟨36902, by decide⟩,⟨36903, by decide⟩,⟨36904, by decide⟩,⟨36905, by decide⟩,⟨36906, by decide⟩,⟨36907, by decide⟩,⟨36908, by decide⟩,⟨36909, by decide⟩,⟨36910, by decide⟩,⟨36911, by decide⟩,⟨36912, by decide⟩]
def part5 : List (Fin 77381) := [⟨36913, by decide⟩,⟨36914, by decide⟩,⟨36915, by decide⟩,⟨36916, by decide⟩,⟨36917, by decide⟩,⟨36918, by decide⟩,⟨36919, by decide⟩,⟨36920, by decide⟩,⟨36921, by decide⟩,⟨36922, by decide⟩,⟨36923, by decide⟩,⟨36924, by decide⟩,⟨36925, by decide⟩,⟨36926, by decide⟩,⟨36927, by decide⟩,⟨36928, by decide⟩]
def part6 : List (Fin 77381) := [⟨36929, by decide⟩,⟨36930, by decide⟩,⟨36931, by decide⟩,⟨36932, by decide⟩,⟨36933, by decide⟩,⟨36934, by decide⟩,⟨36935, by decide⟩,⟨36936, by decide⟩,⟨36937, by decide⟩,⟨36938, by decide⟩,⟨36939, by decide⟩,⟨36940, by decide⟩,⟨36941, by decide⟩,⟨36942, by decide⟩,⟨36943, by decide⟩,⟨36944, by decide⟩]
def part7 : List (Fin 77381) := [⟨36945, by decide⟩,⟨36946, by decide⟩,⟨36947, by decide⟩,⟨36948, by decide⟩,⟨36949, by decide⟩,⟨36950, by decide⟩,⟨36951, by decide⟩,⟨36952, by decide⟩,⟨36953, by decide⟩,⟨36954, by decide⟩,⟨36955, by decide⟩,⟨36956, by decide⟩,⟨36957, by decide⟩,⟨36958, by decide⟩,⟨36959, by decide⟩,⟨36960, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36833 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36833 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36833
