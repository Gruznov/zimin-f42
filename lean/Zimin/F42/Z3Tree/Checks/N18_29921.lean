import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29921`: IDs 29921 … 30048

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29921 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29921
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29921, by decide⟩,⟨29922, by decide⟩,⟨29923, by decide⟩,⟨29924, by decide⟩,⟨29925, by decide⟩,⟨29926, by decide⟩,⟨29927, by decide⟩,⟨29928, by decide⟩,⟨29929, by decide⟩,⟨29930, by decide⟩,⟨29931, by decide⟩,⟨29932, by decide⟩,⟨29933, by decide⟩,⟨29934, by decide⟩,⟨29935, by decide⟩,⟨29936, by decide⟩]
def part1 : List (Fin 77381) := [⟨29937, by decide⟩,⟨29938, by decide⟩,⟨29939, by decide⟩,⟨29940, by decide⟩,⟨29941, by decide⟩,⟨29942, by decide⟩,⟨29943, by decide⟩,⟨29944, by decide⟩,⟨29945, by decide⟩,⟨29946, by decide⟩,⟨29947, by decide⟩,⟨29948, by decide⟩,⟨29949, by decide⟩,⟨29950, by decide⟩,⟨29951, by decide⟩,⟨29952, by decide⟩]
def part2 : List (Fin 77381) := [⟨29953, by decide⟩,⟨29954, by decide⟩,⟨29955, by decide⟩,⟨29956, by decide⟩,⟨29957, by decide⟩,⟨29958, by decide⟩,⟨29959, by decide⟩,⟨29960, by decide⟩,⟨29961, by decide⟩,⟨29962, by decide⟩,⟨29963, by decide⟩,⟨29964, by decide⟩,⟨29965, by decide⟩,⟨29966, by decide⟩,⟨29967, by decide⟩,⟨29968, by decide⟩]
def part3 : List (Fin 77381) := [⟨29969, by decide⟩,⟨29970, by decide⟩,⟨29971, by decide⟩,⟨29972, by decide⟩,⟨29973, by decide⟩,⟨29974, by decide⟩,⟨29975, by decide⟩,⟨29976, by decide⟩,⟨29977, by decide⟩,⟨29978, by decide⟩,⟨29979, by decide⟩,⟨29980, by decide⟩,⟨29981, by decide⟩,⟨29982, by decide⟩,⟨29983, by decide⟩,⟨29984, by decide⟩]
def part4 : List (Fin 77381) := [⟨29985, by decide⟩,⟨29986, by decide⟩,⟨29987, by decide⟩,⟨29988, by decide⟩,⟨29989, by decide⟩,⟨29990, by decide⟩,⟨29991, by decide⟩,⟨29992, by decide⟩,⟨29993, by decide⟩,⟨29994, by decide⟩,⟨29995, by decide⟩,⟨29996, by decide⟩,⟨29997, by decide⟩,⟨29998, by decide⟩,⟨29999, by decide⟩,⟨30000, by decide⟩]
def part5 : List (Fin 77381) := [⟨30001, by decide⟩,⟨30002, by decide⟩,⟨30003, by decide⟩,⟨30004, by decide⟩,⟨30005, by decide⟩,⟨30006, by decide⟩,⟨30007, by decide⟩,⟨30008, by decide⟩,⟨30009, by decide⟩,⟨30010, by decide⟩,⟨30011, by decide⟩,⟨30012, by decide⟩,⟨30013, by decide⟩,⟨30014, by decide⟩,⟨30015, by decide⟩,⟨30016, by decide⟩]
def part6 : List (Fin 77381) := [⟨30017, by decide⟩,⟨30018, by decide⟩,⟨30019, by decide⟩,⟨30020, by decide⟩,⟨30021, by decide⟩,⟨30022, by decide⟩,⟨30023, by decide⟩,⟨30024, by decide⟩,⟨30025, by decide⟩,⟨30026, by decide⟩,⟨30027, by decide⟩,⟨30028, by decide⟩,⟨30029, by decide⟩,⟨30030, by decide⟩,⟨30031, by decide⟩,⟨30032, by decide⟩]
def part7 : List (Fin 77381) := [⟨30033, by decide⟩,⟨30034, by decide⟩,⟨30035, by decide⟩,⟨30036, by decide⟩,⟨30037, by decide⟩,⟨30038, by decide⟩,⟨30039, by decide⟩,⟨30040, by decide⟩,⟨30041, by decide⟩,⟨30042, by decide⟩,⟨30043, by decide⟩,⟨30044, by decide⟩,⟨30045, by decide⟩,⟨30046, by decide⟩,⟨30047, by decide⟩,⟨30048, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29921 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29921 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29921
