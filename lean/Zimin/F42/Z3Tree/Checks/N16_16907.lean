import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16907`: IDs 16907 … 17034

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16907 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16907
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16907, by decide⟩,⟨16908, by decide⟩,⟨16909, by decide⟩,⟨16910, by decide⟩,⟨16911, by decide⟩,⟨16912, by decide⟩,⟨16913, by decide⟩,⟨16914, by decide⟩,⟨16915, by decide⟩,⟨16916, by decide⟩,⟨16917, by decide⟩,⟨16918, by decide⟩,⟨16919, by decide⟩,⟨16920, by decide⟩,⟨16921, by decide⟩,⟨16922, by decide⟩]
def part1 : List (Fin 77381) := [⟨16923, by decide⟩,⟨16924, by decide⟩,⟨16925, by decide⟩,⟨16926, by decide⟩,⟨16927, by decide⟩,⟨16928, by decide⟩,⟨16929, by decide⟩,⟨16930, by decide⟩,⟨16931, by decide⟩,⟨16932, by decide⟩,⟨16933, by decide⟩,⟨16934, by decide⟩,⟨16935, by decide⟩,⟨16936, by decide⟩,⟨16937, by decide⟩,⟨16938, by decide⟩]
def part2 : List (Fin 77381) := [⟨16939, by decide⟩,⟨16940, by decide⟩,⟨16941, by decide⟩,⟨16942, by decide⟩,⟨16943, by decide⟩,⟨16944, by decide⟩,⟨16945, by decide⟩,⟨16946, by decide⟩,⟨16947, by decide⟩,⟨16948, by decide⟩,⟨16949, by decide⟩,⟨16950, by decide⟩,⟨16951, by decide⟩,⟨16952, by decide⟩,⟨16953, by decide⟩,⟨16954, by decide⟩]
def part3 : List (Fin 77381) := [⟨16955, by decide⟩,⟨16956, by decide⟩,⟨16957, by decide⟩,⟨16958, by decide⟩,⟨16959, by decide⟩,⟨16960, by decide⟩,⟨16961, by decide⟩,⟨16962, by decide⟩,⟨16963, by decide⟩,⟨16964, by decide⟩,⟨16965, by decide⟩,⟨16966, by decide⟩,⟨16967, by decide⟩,⟨16968, by decide⟩,⟨16969, by decide⟩,⟨16970, by decide⟩]
def part4 : List (Fin 77381) := [⟨16971, by decide⟩,⟨16972, by decide⟩,⟨16973, by decide⟩,⟨16974, by decide⟩,⟨16975, by decide⟩,⟨16976, by decide⟩,⟨16977, by decide⟩,⟨16978, by decide⟩,⟨16979, by decide⟩,⟨16980, by decide⟩,⟨16981, by decide⟩,⟨16982, by decide⟩,⟨16983, by decide⟩,⟨16984, by decide⟩,⟨16985, by decide⟩,⟨16986, by decide⟩]
def part5 : List (Fin 77381) := [⟨16987, by decide⟩,⟨16988, by decide⟩,⟨16989, by decide⟩,⟨16990, by decide⟩,⟨16991, by decide⟩,⟨16992, by decide⟩,⟨16993, by decide⟩,⟨16994, by decide⟩,⟨16995, by decide⟩,⟨16996, by decide⟩,⟨16997, by decide⟩,⟨16998, by decide⟩,⟨16999, by decide⟩,⟨17000, by decide⟩,⟨17001, by decide⟩,⟨17002, by decide⟩]
def part6 : List (Fin 77381) := [⟨17003, by decide⟩,⟨17004, by decide⟩,⟨17005, by decide⟩,⟨17006, by decide⟩,⟨17007, by decide⟩,⟨17008, by decide⟩,⟨17009, by decide⟩,⟨17010, by decide⟩,⟨17011, by decide⟩,⟨17012, by decide⟩,⟨17013, by decide⟩,⟨17014, by decide⟩,⟨17015, by decide⟩,⟨17016, by decide⟩,⟨17017, by decide⟩,⟨17018, by decide⟩]
def part7 : List (Fin 77381) := [⟨17019, by decide⟩,⟨17020, by decide⟩,⟨17021, by decide⟩,⟨17022, by decide⟩,⟨17023, by decide⟩,⟨17024, by decide⟩,⟨17025, by decide⟩,⟨17026, by decide⟩,⟨17027, by decide⟩,⟨17028, by decide⟩,⟨17029, by decide⟩,⟨17030, by decide⟩,⟨17031, by decide⟩,⟨17032, by decide⟩,⟨17033, by decide⟩,⟨17034, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16907 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16907 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16907
