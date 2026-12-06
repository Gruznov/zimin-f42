import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33889`: IDs 33889 … 34016

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33889 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33889
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33889, by decide⟩,⟨33890, by decide⟩,⟨33891, by decide⟩,⟨33892, by decide⟩,⟨33893, by decide⟩,⟨33894, by decide⟩,⟨33895, by decide⟩,⟨33896, by decide⟩,⟨33897, by decide⟩,⟨33898, by decide⟩,⟨33899, by decide⟩,⟨33900, by decide⟩,⟨33901, by decide⟩,⟨33902, by decide⟩,⟨33903, by decide⟩,⟨33904, by decide⟩]
def part1 : List (Fin 77381) := [⟨33905, by decide⟩,⟨33906, by decide⟩,⟨33907, by decide⟩,⟨33908, by decide⟩,⟨33909, by decide⟩,⟨33910, by decide⟩,⟨33911, by decide⟩,⟨33912, by decide⟩,⟨33913, by decide⟩,⟨33914, by decide⟩,⟨33915, by decide⟩,⟨33916, by decide⟩,⟨33917, by decide⟩,⟨33918, by decide⟩,⟨33919, by decide⟩,⟨33920, by decide⟩]
def part2 : List (Fin 77381) := [⟨33921, by decide⟩,⟨33922, by decide⟩,⟨33923, by decide⟩,⟨33924, by decide⟩,⟨33925, by decide⟩,⟨33926, by decide⟩,⟨33927, by decide⟩,⟨33928, by decide⟩,⟨33929, by decide⟩,⟨33930, by decide⟩,⟨33931, by decide⟩,⟨33932, by decide⟩,⟨33933, by decide⟩,⟨33934, by decide⟩,⟨33935, by decide⟩,⟨33936, by decide⟩]
def part3 : List (Fin 77381) := [⟨33937, by decide⟩,⟨33938, by decide⟩,⟨33939, by decide⟩,⟨33940, by decide⟩,⟨33941, by decide⟩,⟨33942, by decide⟩,⟨33943, by decide⟩,⟨33944, by decide⟩,⟨33945, by decide⟩,⟨33946, by decide⟩,⟨33947, by decide⟩,⟨33948, by decide⟩,⟨33949, by decide⟩,⟨33950, by decide⟩,⟨33951, by decide⟩,⟨33952, by decide⟩]
def part4 : List (Fin 77381) := [⟨33953, by decide⟩,⟨33954, by decide⟩,⟨33955, by decide⟩,⟨33956, by decide⟩,⟨33957, by decide⟩,⟨33958, by decide⟩,⟨33959, by decide⟩,⟨33960, by decide⟩,⟨33961, by decide⟩,⟨33962, by decide⟩,⟨33963, by decide⟩,⟨33964, by decide⟩,⟨33965, by decide⟩,⟨33966, by decide⟩,⟨33967, by decide⟩,⟨33968, by decide⟩]
def part5 : List (Fin 77381) := [⟨33969, by decide⟩,⟨33970, by decide⟩,⟨33971, by decide⟩,⟨33972, by decide⟩,⟨33973, by decide⟩,⟨33974, by decide⟩,⟨33975, by decide⟩,⟨33976, by decide⟩,⟨33977, by decide⟩,⟨33978, by decide⟩,⟨33979, by decide⟩,⟨33980, by decide⟩,⟨33981, by decide⟩,⟨33982, by decide⟩,⟨33983, by decide⟩,⟨33984, by decide⟩]
def part6 : List (Fin 77381) := [⟨33985, by decide⟩,⟨33986, by decide⟩,⟨33987, by decide⟩,⟨33988, by decide⟩,⟨33989, by decide⟩,⟨33990, by decide⟩,⟨33991, by decide⟩,⟨33992, by decide⟩,⟨33993, by decide⟩,⟨33994, by decide⟩,⟨33995, by decide⟩,⟨33996, by decide⟩,⟨33997, by decide⟩,⟨33998, by decide⟩,⟨33999, by decide⟩,⟨34000, by decide⟩]
def part7 : List (Fin 77381) := [⟨34001, by decide⟩,⟨34002, by decide⟩,⟨34003, by decide⟩,⟨34004, by decide⟩,⟨34005, by decide⟩,⟨34006, by decide⟩,⟨34007, by decide⟩,⟨34008, by decide⟩,⟨34009, by decide⟩,⟨34010, by decide⟩,⟨34011, by decide⟩,⟨34012, by decide⟩,⟨34013, by decide⟩,⟨34014, by decide⟩,⟨34015, by decide⟩,⟨34016, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33889 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33889 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33889
