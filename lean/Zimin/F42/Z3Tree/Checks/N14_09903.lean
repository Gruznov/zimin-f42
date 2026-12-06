import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09903`: IDs 9903 … 10030

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9903 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09903
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9903, by decide⟩,⟨9904, by decide⟩,⟨9905, by decide⟩,⟨9906, by decide⟩,⟨9907, by decide⟩,⟨9908, by decide⟩,⟨9909, by decide⟩,⟨9910, by decide⟩,⟨9911, by decide⟩,⟨9912, by decide⟩,⟨9913, by decide⟩,⟨9914, by decide⟩,⟨9915, by decide⟩,⟨9916, by decide⟩,⟨9917, by decide⟩,⟨9918, by decide⟩]
def part1 : List (Fin 77381) := [⟨9919, by decide⟩,⟨9920, by decide⟩,⟨9921, by decide⟩,⟨9922, by decide⟩,⟨9923, by decide⟩,⟨9924, by decide⟩,⟨9925, by decide⟩,⟨9926, by decide⟩,⟨9927, by decide⟩,⟨9928, by decide⟩,⟨9929, by decide⟩,⟨9930, by decide⟩,⟨9931, by decide⟩,⟨9932, by decide⟩,⟨9933, by decide⟩,⟨9934, by decide⟩]
def part2 : List (Fin 77381) := [⟨9935, by decide⟩,⟨9936, by decide⟩,⟨9937, by decide⟩,⟨9938, by decide⟩,⟨9939, by decide⟩,⟨9940, by decide⟩,⟨9941, by decide⟩,⟨9942, by decide⟩,⟨9943, by decide⟩,⟨9944, by decide⟩,⟨9945, by decide⟩,⟨9946, by decide⟩,⟨9947, by decide⟩,⟨9948, by decide⟩,⟨9949, by decide⟩,⟨9950, by decide⟩]
def part3 : List (Fin 77381) := [⟨9951, by decide⟩,⟨9952, by decide⟩,⟨9953, by decide⟩,⟨9954, by decide⟩,⟨9955, by decide⟩,⟨9956, by decide⟩,⟨9957, by decide⟩,⟨9958, by decide⟩,⟨9959, by decide⟩,⟨9960, by decide⟩,⟨9961, by decide⟩,⟨9962, by decide⟩,⟨9963, by decide⟩,⟨9964, by decide⟩,⟨9965, by decide⟩,⟨9966, by decide⟩]
def part4 : List (Fin 77381) := [⟨9967, by decide⟩,⟨9968, by decide⟩,⟨9969, by decide⟩,⟨9970, by decide⟩,⟨9971, by decide⟩,⟨9972, by decide⟩,⟨9973, by decide⟩,⟨9974, by decide⟩,⟨9975, by decide⟩,⟨9976, by decide⟩,⟨9977, by decide⟩,⟨9978, by decide⟩,⟨9979, by decide⟩,⟨9980, by decide⟩,⟨9981, by decide⟩,⟨9982, by decide⟩]
def part5 : List (Fin 77381) := [⟨9983, by decide⟩,⟨9984, by decide⟩,⟨9985, by decide⟩,⟨9986, by decide⟩,⟨9987, by decide⟩,⟨9988, by decide⟩,⟨9989, by decide⟩,⟨9990, by decide⟩,⟨9991, by decide⟩,⟨9992, by decide⟩,⟨9993, by decide⟩,⟨9994, by decide⟩,⟨9995, by decide⟩,⟨9996, by decide⟩,⟨9997, by decide⟩,⟨9998, by decide⟩]
def part6 : List (Fin 77381) := [⟨9999, by decide⟩,⟨10000, by decide⟩,⟨10001, by decide⟩,⟨10002, by decide⟩,⟨10003, by decide⟩,⟨10004, by decide⟩,⟨10005, by decide⟩,⟨10006, by decide⟩,⟨10007, by decide⟩,⟨10008, by decide⟩,⟨10009, by decide⟩,⟨10010, by decide⟩,⟨10011, by decide⟩,⟨10012, by decide⟩,⟨10013, by decide⟩,⟨10014, by decide⟩]
def part7 : List (Fin 77381) := [⟨10015, by decide⟩,⟨10016, by decide⟩,⟨10017, by decide⟩,⟨10018, by decide⟩,⟨10019, by decide⟩,⟨10020, by decide⟩,⟨10021, by decide⟩,⟨10022, by decide⟩,⟨10023, by decide⟩,⟨10024, by decide⟩,⟨10025, by decide⟩,⟨10026, by decide⟩,⟨10027, by decide⟩,⟨10028, by decide⟩,⟨10029, by decide⟩,⟨10030, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9903 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9903 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09903
