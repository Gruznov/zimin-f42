import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_62915`: IDs 62915 … 63042

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62915 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_62915
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62915, by decide⟩,⟨62916, by decide⟩,⟨62917, by decide⟩,⟨62918, by decide⟩,⟨62919, by decide⟩,⟨62920, by decide⟩,⟨62921, by decide⟩,⟨62922, by decide⟩,⟨62923, by decide⟩,⟨62924, by decide⟩,⟨62925, by decide⟩,⟨62926, by decide⟩,⟨62927, by decide⟩,⟨62928, by decide⟩,⟨62929, by decide⟩,⟨62930, by decide⟩]
def part1 : List (Fin 77381) := [⟨62931, by decide⟩,⟨62932, by decide⟩,⟨62933, by decide⟩,⟨62934, by decide⟩,⟨62935, by decide⟩,⟨62936, by decide⟩,⟨62937, by decide⟩,⟨62938, by decide⟩,⟨62939, by decide⟩,⟨62940, by decide⟩,⟨62941, by decide⟩,⟨62942, by decide⟩,⟨62943, by decide⟩,⟨62944, by decide⟩,⟨62945, by decide⟩,⟨62946, by decide⟩]
def part2 : List (Fin 77381) := [⟨62947, by decide⟩,⟨62948, by decide⟩,⟨62949, by decide⟩,⟨62950, by decide⟩,⟨62951, by decide⟩,⟨62952, by decide⟩,⟨62953, by decide⟩,⟨62954, by decide⟩,⟨62955, by decide⟩,⟨62956, by decide⟩,⟨62957, by decide⟩,⟨62958, by decide⟩,⟨62959, by decide⟩,⟨62960, by decide⟩,⟨62961, by decide⟩,⟨62962, by decide⟩]
def part3 : List (Fin 77381) := [⟨62963, by decide⟩,⟨62964, by decide⟩,⟨62965, by decide⟩,⟨62966, by decide⟩,⟨62967, by decide⟩,⟨62968, by decide⟩,⟨62969, by decide⟩,⟨62970, by decide⟩,⟨62971, by decide⟩,⟨62972, by decide⟩,⟨62973, by decide⟩,⟨62974, by decide⟩,⟨62975, by decide⟩,⟨62976, by decide⟩,⟨62977, by decide⟩,⟨62978, by decide⟩]
def part4 : List (Fin 77381) := [⟨62979, by decide⟩,⟨62980, by decide⟩,⟨62981, by decide⟩,⟨62982, by decide⟩,⟨62983, by decide⟩,⟨62984, by decide⟩,⟨62985, by decide⟩,⟨62986, by decide⟩,⟨62987, by decide⟩,⟨62988, by decide⟩,⟨62989, by decide⟩,⟨62990, by decide⟩,⟨62991, by decide⟩,⟨62992, by decide⟩,⟨62993, by decide⟩,⟨62994, by decide⟩]
def part5 : List (Fin 77381) := [⟨62995, by decide⟩,⟨62996, by decide⟩,⟨62997, by decide⟩,⟨62998, by decide⟩,⟨62999, by decide⟩,⟨63000, by decide⟩,⟨63001, by decide⟩,⟨63002, by decide⟩,⟨63003, by decide⟩,⟨63004, by decide⟩,⟨63005, by decide⟩,⟨63006, by decide⟩,⟨63007, by decide⟩,⟨63008, by decide⟩,⟨63009, by decide⟩,⟨63010, by decide⟩]
def part6 : List (Fin 77381) := [⟨63011, by decide⟩,⟨63012, by decide⟩,⟨63013, by decide⟩,⟨63014, by decide⟩,⟨63015, by decide⟩,⟨63016, by decide⟩,⟨63017, by decide⟩,⟨63018, by decide⟩,⟨63019, by decide⟩,⟨63020, by decide⟩,⟨63021, by decide⟩,⟨63022, by decide⟩,⟨63023, by decide⟩,⟨63024, by decide⟩,⟨63025, by decide⟩,⟨63026, by decide⟩]
def part7 : List (Fin 77381) := [⟨63027, by decide⟩,⟨63028, by decide⟩,⟨63029, by decide⟩,⟨63030, by decide⟩,⟨63031, by decide⟩,⟨63032, by decide⟩,⟨63033, by decide⟩,⟨63034, by decide⟩,⟨63035, by decide⟩,⟨63036, by decide⟩,⟨63037, by decide⟩,⟨63038, by decide⟩,⟨63039, by decide⟩,⟨63040, by decide⟩,⟨63041, by decide⟩,⟨63042, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62915 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62915 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_62915
