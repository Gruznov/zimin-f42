import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05883`: IDs 5883 … 6010

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5883 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05883
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5883, by decide⟩,⟨5884, by decide⟩,⟨5885, by decide⟩,⟨5886, by decide⟩,⟨5887, by decide⟩,⟨5888, by decide⟩,⟨5889, by decide⟩,⟨5890, by decide⟩,⟨5891, by decide⟩,⟨5892, by decide⟩,⟨5893, by decide⟩,⟨5894, by decide⟩,⟨5895, by decide⟩,⟨5896, by decide⟩,⟨5897, by decide⟩,⟨5898, by decide⟩]
def part1 : List (Fin 77381) := [⟨5899, by decide⟩,⟨5900, by decide⟩,⟨5901, by decide⟩,⟨5902, by decide⟩,⟨5903, by decide⟩,⟨5904, by decide⟩,⟨5905, by decide⟩,⟨5906, by decide⟩,⟨5907, by decide⟩,⟨5908, by decide⟩,⟨5909, by decide⟩,⟨5910, by decide⟩,⟨5911, by decide⟩,⟨5912, by decide⟩,⟨5913, by decide⟩,⟨5914, by decide⟩]
def part2 : List (Fin 77381) := [⟨5915, by decide⟩,⟨5916, by decide⟩,⟨5917, by decide⟩,⟨5918, by decide⟩,⟨5919, by decide⟩,⟨5920, by decide⟩,⟨5921, by decide⟩,⟨5922, by decide⟩,⟨5923, by decide⟩,⟨5924, by decide⟩,⟨5925, by decide⟩,⟨5926, by decide⟩,⟨5927, by decide⟩,⟨5928, by decide⟩,⟨5929, by decide⟩,⟨5930, by decide⟩]
def part3 : List (Fin 77381) := [⟨5931, by decide⟩,⟨5932, by decide⟩,⟨5933, by decide⟩,⟨5934, by decide⟩,⟨5935, by decide⟩,⟨5936, by decide⟩,⟨5937, by decide⟩,⟨5938, by decide⟩,⟨5939, by decide⟩,⟨5940, by decide⟩,⟨5941, by decide⟩,⟨5942, by decide⟩,⟨5943, by decide⟩,⟨5944, by decide⟩,⟨5945, by decide⟩,⟨5946, by decide⟩]
def part4 : List (Fin 77381) := [⟨5947, by decide⟩,⟨5948, by decide⟩,⟨5949, by decide⟩,⟨5950, by decide⟩,⟨5951, by decide⟩,⟨5952, by decide⟩,⟨5953, by decide⟩,⟨5954, by decide⟩,⟨5955, by decide⟩,⟨5956, by decide⟩,⟨5957, by decide⟩,⟨5958, by decide⟩,⟨5959, by decide⟩,⟨5960, by decide⟩,⟨5961, by decide⟩,⟨5962, by decide⟩]
def part5 : List (Fin 77381) := [⟨5963, by decide⟩,⟨5964, by decide⟩,⟨5965, by decide⟩,⟨5966, by decide⟩,⟨5967, by decide⟩,⟨5968, by decide⟩,⟨5969, by decide⟩,⟨5970, by decide⟩,⟨5971, by decide⟩,⟨5972, by decide⟩,⟨5973, by decide⟩,⟨5974, by decide⟩,⟨5975, by decide⟩,⟨5976, by decide⟩,⟨5977, by decide⟩,⟨5978, by decide⟩]
def part6 : List (Fin 77381) := [⟨5979, by decide⟩,⟨5980, by decide⟩,⟨5981, by decide⟩,⟨5982, by decide⟩,⟨5983, by decide⟩,⟨5984, by decide⟩,⟨5985, by decide⟩,⟨5986, by decide⟩,⟨5987, by decide⟩,⟨5988, by decide⟩,⟨5989, by decide⟩,⟨5990, by decide⟩,⟨5991, by decide⟩,⟨5992, by decide⟩,⟨5993, by decide⟩,⟨5994, by decide⟩]
def part7 : List (Fin 77381) := [⟨5995, by decide⟩,⟨5996, by decide⟩,⟨5997, by decide⟩,⟨5998, by decide⟩,⟨5999, by decide⟩,⟨6000, by decide⟩,⟨6001, by decide⟩,⟨6002, by decide⟩,⟨6003, by decide⟩,⟨6004, by decide⟩,⟨6005, by decide⟩,⟨6006, by decide⟩,⟨6007, by decide⟩,⟨6008, by decide⟩,⟨6009, by decide⟩,⟨6010, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5883 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5883 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05883
