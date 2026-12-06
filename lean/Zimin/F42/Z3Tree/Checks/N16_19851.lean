import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19851`: IDs 19851 … 19978

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19851 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19851
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19851, by decide⟩,⟨19852, by decide⟩,⟨19853, by decide⟩,⟨19854, by decide⟩,⟨19855, by decide⟩,⟨19856, by decide⟩,⟨19857, by decide⟩,⟨19858, by decide⟩,⟨19859, by decide⟩,⟨19860, by decide⟩,⟨19861, by decide⟩,⟨19862, by decide⟩,⟨19863, by decide⟩,⟨19864, by decide⟩,⟨19865, by decide⟩,⟨19866, by decide⟩]
def part1 : List (Fin 77381) := [⟨19867, by decide⟩,⟨19868, by decide⟩,⟨19869, by decide⟩,⟨19870, by decide⟩,⟨19871, by decide⟩,⟨19872, by decide⟩,⟨19873, by decide⟩,⟨19874, by decide⟩,⟨19875, by decide⟩,⟨19876, by decide⟩,⟨19877, by decide⟩,⟨19878, by decide⟩,⟨19879, by decide⟩,⟨19880, by decide⟩,⟨19881, by decide⟩,⟨19882, by decide⟩]
def part2 : List (Fin 77381) := [⟨19883, by decide⟩,⟨19884, by decide⟩,⟨19885, by decide⟩,⟨19886, by decide⟩,⟨19887, by decide⟩,⟨19888, by decide⟩,⟨19889, by decide⟩,⟨19890, by decide⟩,⟨19891, by decide⟩,⟨19892, by decide⟩,⟨19893, by decide⟩,⟨19894, by decide⟩,⟨19895, by decide⟩,⟨19896, by decide⟩,⟨19897, by decide⟩,⟨19898, by decide⟩]
def part3 : List (Fin 77381) := [⟨19899, by decide⟩,⟨19900, by decide⟩,⟨19901, by decide⟩,⟨19902, by decide⟩,⟨19903, by decide⟩,⟨19904, by decide⟩,⟨19905, by decide⟩,⟨19906, by decide⟩,⟨19907, by decide⟩,⟨19908, by decide⟩,⟨19909, by decide⟩,⟨19910, by decide⟩,⟨19911, by decide⟩,⟨19912, by decide⟩,⟨19913, by decide⟩,⟨19914, by decide⟩]
def part4 : List (Fin 77381) := [⟨19915, by decide⟩,⟨19916, by decide⟩,⟨19917, by decide⟩,⟨19918, by decide⟩,⟨19919, by decide⟩,⟨19920, by decide⟩,⟨19921, by decide⟩,⟨19922, by decide⟩,⟨19923, by decide⟩,⟨19924, by decide⟩,⟨19925, by decide⟩,⟨19926, by decide⟩,⟨19927, by decide⟩,⟨19928, by decide⟩,⟨19929, by decide⟩,⟨19930, by decide⟩]
def part5 : List (Fin 77381) := [⟨19931, by decide⟩,⟨19932, by decide⟩,⟨19933, by decide⟩,⟨19934, by decide⟩,⟨19935, by decide⟩,⟨19936, by decide⟩,⟨19937, by decide⟩,⟨19938, by decide⟩,⟨19939, by decide⟩,⟨19940, by decide⟩,⟨19941, by decide⟩,⟨19942, by decide⟩,⟨19943, by decide⟩,⟨19944, by decide⟩,⟨19945, by decide⟩,⟨19946, by decide⟩]
def part6 : List (Fin 77381) := [⟨19947, by decide⟩,⟨19948, by decide⟩,⟨19949, by decide⟩,⟨19950, by decide⟩,⟨19951, by decide⟩,⟨19952, by decide⟩,⟨19953, by decide⟩,⟨19954, by decide⟩,⟨19955, by decide⟩,⟨19956, by decide⟩,⟨19957, by decide⟩,⟨19958, by decide⟩,⟨19959, by decide⟩,⟨19960, by decide⟩,⟨19961, by decide⟩,⟨19962, by decide⟩]
def part7 : List (Fin 77381) := [⟨19963, by decide⟩,⟨19964, by decide⟩,⟨19965, by decide⟩,⟨19966, by decide⟩,⟨19967, by decide⟩,⟨19968, by decide⟩,⟨19969, by decide⟩,⟨19970, by decide⟩,⟨19971, by decide⟩,⟨19972, by decide⟩,⟨19973, by decide⟩,⟨19974, by decide⟩,⟨19975, by decide⟩,⟨19976, by decide⟩,⟨19977, by decide⟩,⟨19978, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19851 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19851 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19851
