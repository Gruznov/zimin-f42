import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_28897`: IDs 28897 … 29024

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28897 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_28897
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28897, by decide⟩,⟨28898, by decide⟩,⟨28899, by decide⟩,⟨28900, by decide⟩,⟨28901, by decide⟩,⟨28902, by decide⟩,⟨28903, by decide⟩,⟨28904, by decide⟩,⟨28905, by decide⟩,⟨28906, by decide⟩,⟨28907, by decide⟩,⟨28908, by decide⟩,⟨28909, by decide⟩,⟨28910, by decide⟩,⟨28911, by decide⟩,⟨28912, by decide⟩]
def part1 : List (Fin 77381) := [⟨28913, by decide⟩,⟨28914, by decide⟩,⟨28915, by decide⟩,⟨28916, by decide⟩,⟨28917, by decide⟩,⟨28918, by decide⟩,⟨28919, by decide⟩,⟨28920, by decide⟩,⟨28921, by decide⟩,⟨28922, by decide⟩,⟨28923, by decide⟩,⟨28924, by decide⟩,⟨28925, by decide⟩,⟨28926, by decide⟩,⟨28927, by decide⟩,⟨28928, by decide⟩]
def part2 : List (Fin 77381) := [⟨28929, by decide⟩,⟨28930, by decide⟩,⟨28931, by decide⟩,⟨28932, by decide⟩,⟨28933, by decide⟩,⟨28934, by decide⟩,⟨28935, by decide⟩,⟨28936, by decide⟩,⟨28937, by decide⟩,⟨28938, by decide⟩,⟨28939, by decide⟩,⟨28940, by decide⟩,⟨28941, by decide⟩,⟨28942, by decide⟩,⟨28943, by decide⟩,⟨28944, by decide⟩]
def part3 : List (Fin 77381) := [⟨28945, by decide⟩,⟨28946, by decide⟩,⟨28947, by decide⟩,⟨28948, by decide⟩,⟨28949, by decide⟩,⟨28950, by decide⟩,⟨28951, by decide⟩,⟨28952, by decide⟩,⟨28953, by decide⟩,⟨28954, by decide⟩,⟨28955, by decide⟩,⟨28956, by decide⟩,⟨28957, by decide⟩,⟨28958, by decide⟩,⟨28959, by decide⟩,⟨28960, by decide⟩]
def part4 : List (Fin 77381) := [⟨28961, by decide⟩,⟨28962, by decide⟩,⟨28963, by decide⟩,⟨28964, by decide⟩,⟨28965, by decide⟩,⟨28966, by decide⟩,⟨28967, by decide⟩,⟨28968, by decide⟩,⟨28969, by decide⟩,⟨28970, by decide⟩,⟨28971, by decide⟩,⟨28972, by decide⟩,⟨28973, by decide⟩,⟨28974, by decide⟩,⟨28975, by decide⟩,⟨28976, by decide⟩]
def part5 : List (Fin 77381) := [⟨28977, by decide⟩,⟨28978, by decide⟩,⟨28979, by decide⟩,⟨28980, by decide⟩,⟨28981, by decide⟩,⟨28982, by decide⟩,⟨28983, by decide⟩,⟨28984, by decide⟩,⟨28985, by decide⟩,⟨28986, by decide⟩,⟨28987, by decide⟩,⟨28988, by decide⟩,⟨28989, by decide⟩,⟨28990, by decide⟩,⟨28991, by decide⟩,⟨28992, by decide⟩]
def part6 : List (Fin 77381) := [⟨28993, by decide⟩,⟨28994, by decide⟩,⟨28995, by decide⟩,⟨28996, by decide⟩,⟨28997, by decide⟩,⟨28998, by decide⟩,⟨28999, by decide⟩,⟨29000, by decide⟩,⟨29001, by decide⟩,⟨29002, by decide⟩,⟨29003, by decide⟩,⟨29004, by decide⟩,⟨29005, by decide⟩,⟨29006, by decide⟩,⟨29007, by decide⟩,⟨29008, by decide⟩]
def part7 : List (Fin 77381) := [⟨29009, by decide⟩,⟨29010, by decide⟩,⟨29011, by decide⟩,⟨29012, by decide⟩,⟨29013, by decide⟩,⟨29014, by decide⟩,⟨29015, by decide⟩,⟨29016, by decide⟩,⟨29017, by decide⟩,⟨29018, by decide⟩,⟨29019, by decide⟩,⟨29020, by decide⟩,⟨29021, by decide⟩,⟨29022, by decide⟩,⟨29023, by decide⟩,⟨29024, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28897 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28897 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_28897
