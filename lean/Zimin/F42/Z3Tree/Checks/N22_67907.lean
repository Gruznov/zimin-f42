import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67907`: IDs 67907 … 68034

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67907 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67907
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67907, by decide⟩,⟨67908, by decide⟩,⟨67909, by decide⟩,⟨67910, by decide⟩,⟨67911, by decide⟩,⟨67912, by decide⟩,⟨67913, by decide⟩,⟨67914, by decide⟩,⟨67915, by decide⟩,⟨67916, by decide⟩,⟨67917, by decide⟩,⟨67918, by decide⟩,⟨67919, by decide⟩,⟨67920, by decide⟩,⟨67921, by decide⟩,⟨67922, by decide⟩]
def part1 : List (Fin 77381) := [⟨67923, by decide⟩,⟨67924, by decide⟩,⟨67925, by decide⟩,⟨67926, by decide⟩,⟨67927, by decide⟩,⟨67928, by decide⟩,⟨67929, by decide⟩,⟨67930, by decide⟩,⟨67931, by decide⟩,⟨67932, by decide⟩,⟨67933, by decide⟩,⟨67934, by decide⟩,⟨67935, by decide⟩,⟨67936, by decide⟩,⟨67937, by decide⟩,⟨67938, by decide⟩]
def part2 : List (Fin 77381) := [⟨67939, by decide⟩,⟨67940, by decide⟩,⟨67941, by decide⟩,⟨67942, by decide⟩,⟨67943, by decide⟩,⟨67944, by decide⟩,⟨67945, by decide⟩,⟨67946, by decide⟩,⟨67947, by decide⟩,⟨67948, by decide⟩,⟨67949, by decide⟩,⟨67950, by decide⟩,⟨67951, by decide⟩,⟨67952, by decide⟩,⟨67953, by decide⟩,⟨67954, by decide⟩]
def part3 : List (Fin 77381) := [⟨67955, by decide⟩,⟨67956, by decide⟩,⟨67957, by decide⟩,⟨67958, by decide⟩,⟨67959, by decide⟩,⟨67960, by decide⟩,⟨67961, by decide⟩,⟨67962, by decide⟩,⟨67963, by decide⟩,⟨67964, by decide⟩,⟨67965, by decide⟩,⟨67966, by decide⟩,⟨67967, by decide⟩,⟨67968, by decide⟩,⟨67969, by decide⟩,⟨67970, by decide⟩]
def part4 : List (Fin 77381) := [⟨67971, by decide⟩,⟨67972, by decide⟩,⟨67973, by decide⟩,⟨67974, by decide⟩,⟨67975, by decide⟩,⟨67976, by decide⟩,⟨67977, by decide⟩,⟨67978, by decide⟩,⟨67979, by decide⟩,⟨67980, by decide⟩,⟨67981, by decide⟩,⟨67982, by decide⟩,⟨67983, by decide⟩,⟨67984, by decide⟩,⟨67985, by decide⟩,⟨67986, by decide⟩]
def part5 : List (Fin 77381) := [⟨67987, by decide⟩,⟨67988, by decide⟩,⟨67989, by decide⟩,⟨67990, by decide⟩,⟨67991, by decide⟩,⟨67992, by decide⟩,⟨67993, by decide⟩,⟨67994, by decide⟩,⟨67995, by decide⟩,⟨67996, by decide⟩,⟨67997, by decide⟩,⟨67998, by decide⟩,⟨67999, by decide⟩,⟨68000, by decide⟩,⟨68001, by decide⟩,⟨68002, by decide⟩]
def part6 : List (Fin 77381) := [⟨68003, by decide⟩,⟨68004, by decide⟩,⟨68005, by decide⟩,⟨68006, by decide⟩,⟨68007, by decide⟩,⟨68008, by decide⟩,⟨68009, by decide⟩,⟨68010, by decide⟩,⟨68011, by decide⟩,⟨68012, by decide⟩,⟨68013, by decide⟩,⟨68014, by decide⟩,⟨68015, by decide⟩,⟨68016, by decide⟩,⟨68017, by decide⟩,⟨68018, by decide⟩]
def part7 : List (Fin 77381) := [⟨68019, by decide⟩,⟨68020, by decide⟩,⟨68021, by decide⟩,⟨68022, by decide⟩,⟨68023, by decide⟩,⟨68024, by decide⟩,⟨68025, by decide⟩,⟨68026, by decide⟩,⟨68027, by decide⟩,⟨68028, by decide⟩,⟨68029, by decide⟩,⟨68030, by decide⟩,⟨68031, by decide⟩,⟨68032, by decide⟩,⟨68033, by decide⟩,⟨68034, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67907 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67907 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67907
