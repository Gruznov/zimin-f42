import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_15883`: IDs 15883 … 16010

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 15883 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_15883
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨15883, by decide⟩,⟨15884, by decide⟩,⟨15885, by decide⟩,⟨15886, by decide⟩,⟨15887, by decide⟩,⟨15888, by decide⟩,⟨15889, by decide⟩,⟨15890, by decide⟩,⟨15891, by decide⟩,⟨15892, by decide⟩,⟨15893, by decide⟩,⟨15894, by decide⟩,⟨15895, by decide⟩,⟨15896, by decide⟩,⟨15897, by decide⟩,⟨15898, by decide⟩]
def part1 : List (Fin 77381) := [⟨15899, by decide⟩,⟨15900, by decide⟩,⟨15901, by decide⟩,⟨15902, by decide⟩,⟨15903, by decide⟩,⟨15904, by decide⟩,⟨15905, by decide⟩,⟨15906, by decide⟩,⟨15907, by decide⟩,⟨15908, by decide⟩,⟨15909, by decide⟩,⟨15910, by decide⟩,⟨15911, by decide⟩,⟨15912, by decide⟩,⟨15913, by decide⟩,⟨15914, by decide⟩]
def part2 : List (Fin 77381) := [⟨15915, by decide⟩,⟨15916, by decide⟩,⟨15917, by decide⟩,⟨15918, by decide⟩,⟨15919, by decide⟩,⟨15920, by decide⟩,⟨15921, by decide⟩,⟨15922, by decide⟩,⟨15923, by decide⟩,⟨15924, by decide⟩,⟨15925, by decide⟩,⟨15926, by decide⟩,⟨15927, by decide⟩,⟨15928, by decide⟩,⟨15929, by decide⟩,⟨15930, by decide⟩]
def part3 : List (Fin 77381) := [⟨15931, by decide⟩,⟨15932, by decide⟩,⟨15933, by decide⟩,⟨15934, by decide⟩,⟨15935, by decide⟩,⟨15936, by decide⟩,⟨15937, by decide⟩,⟨15938, by decide⟩,⟨15939, by decide⟩,⟨15940, by decide⟩,⟨15941, by decide⟩,⟨15942, by decide⟩,⟨15943, by decide⟩,⟨15944, by decide⟩,⟨15945, by decide⟩,⟨15946, by decide⟩]
def part4 : List (Fin 77381) := [⟨15947, by decide⟩,⟨15948, by decide⟩,⟨15949, by decide⟩,⟨15950, by decide⟩,⟨15951, by decide⟩,⟨15952, by decide⟩,⟨15953, by decide⟩,⟨15954, by decide⟩,⟨15955, by decide⟩,⟨15956, by decide⟩,⟨15957, by decide⟩,⟨15958, by decide⟩,⟨15959, by decide⟩,⟨15960, by decide⟩,⟨15961, by decide⟩,⟨15962, by decide⟩]
def part5 : List (Fin 77381) := [⟨15963, by decide⟩,⟨15964, by decide⟩,⟨15965, by decide⟩,⟨15966, by decide⟩,⟨15967, by decide⟩,⟨15968, by decide⟩,⟨15969, by decide⟩,⟨15970, by decide⟩,⟨15971, by decide⟩,⟨15972, by decide⟩,⟨15973, by decide⟩,⟨15974, by decide⟩,⟨15975, by decide⟩,⟨15976, by decide⟩,⟨15977, by decide⟩,⟨15978, by decide⟩]
def part6 : List (Fin 77381) := [⟨15979, by decide⟩,⟨15980, by decide⟩,⟨15981, by decide⟩,⟨15982, by decide⟩,⟨15983, by decide⟩,⟨15984, by decide⟩,⟨15985, by decide⟩,⟨15986, by decide⟩,⟨15987, by decide⟩,⟨15988, by decide⟩,⟨15989, by decide⟩,⟨15990, by decide⟩,⟨15991, by decide⟩,⟨15992, by decide⟩,⟨15993, by decide⟩,⟨15994, by decide⟩]
def part7 : List (Fin 77381) := [⟨15995, by decide⟩,⟨15996, by decide⟩,⟨15997, by decide⟩,⟨15998, by decide⟩,⟨15999, by decide⟩,⟨16000, by decide⟩,⟨16001, by decide⟩,⟨16002, by decide⟩,⟨16003, by decide⟩,⟨16004, by decide⟩,⟨16005, by decide⟩,⟨16006, by decide⟩,⟨16007, by decide⟩,⟨16008, by decide⟩,⟨16009, by decide⟩,⟨16010, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15883 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15883 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_15883
