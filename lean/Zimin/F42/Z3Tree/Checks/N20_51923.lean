import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51923`: IDs 51923 … 52050

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51923 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51923
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51923, by decide⟩,⟨51924, by decide⟩,⟨51925, by decide⟩,⟨51926, by decide⟩,⟨51927, by decide⟩,⟨51928, by decide⟩,⟨51929, by decide⟩,⟨51930, by decide⟩,⟨51931, by decide⟩,⟨51932, by decide⟩,⟨51933, by decide⟩,⟨51934, by decide⟩,⟨51935, by decide⟩,⟨51936, by decide⟩,⟨51937, by decide⟩,⟨51938, by decide⟩]
def part1 : List (Fin 77381) := [⟨51939, by decide⟩,⟨51940, by decide⟩,⟨51941, by decide⟩,⟨51942, by decide⟩,⟨51943, by decide⟩,⟨51944, by decide⟩,⟨51945, by decide⟩,⟨51946, by decide⟩,⟨51947, by decide⟩,⟨51948, by decide⟩,⟨51949, by decide⟩,⟨51950, by decide⟩,⟨51951, by decide⟩,⟨51952, by decide⟩,⟨51953, by decide⟩,⟨51954, by decide⟩]
def part2 : List (Fin 77381) := [⟨51955, by decide⟩,⟨51956, by decide⟩,⟨51957, by decide⟩,⟨51958, by decide⟩,⟨51959, by decide⟩,⟨51960, by decide⟩,⟨51961, by decide⟩,⟨51962, by decide⟩,⟨51963, by decide⟩,⟨51964, by decide⟩,⟨51965, by decide⟩,⟨51966, by decide⟩,⟨51967, by decide⟩,⟨51968, by decide⟩,⟨51969, by decide⟩,⟨51970, by decide⟩]
def part3 : List (Fin 77381) := [⟨51971, by decide⟩,⟨51972, by decide⟩,⟨51973, by decide⟩,⟨51974, by decide⟩,⟨51975, by decide⟩,⟨51976, by decide⟩,⟨51977, by decide⟩,⟨51978, by decide⟩,⟨51979, by decide⟩,⟨51980, by decide⟩,⟨51981, by decide⟩,⟨51982, by decide⟩,⟨51983, by decide⟩,⟨51984, by decide⟩,⟨51985, by decide⟩,⟨51986, by decide⟩]
def part4 : List (Fin 77381) := [⟨51987, by decide⟩,⟨51988, by decide⟩,⟨51989, by decide⟩,⟨51990, by decide⟩,⟨51991, by decide⟩,⟨51992, by decide⟩,⟨51993, by decide⟩,⟨51994, by decide⟩,⟨51995, by decide⟩,⟨51996, by decide⟩,⟨51997, by decide⟩,⟨51998, by decide⟩,⟨51999, by decide⟩,⟨52000, by decide⟩,⟨52001, by decide⟩,⟨52002, by decide⟩]
def part5 : List (Fin 77381) := [⟨52003, by decide⟩,⟨52004, by decide⟩,⟨52005, by decide⟩,⟨52006, by decide⟩,⟨52007, by decide⟩,⟨52008, by decide⟩,⟨52009, by decide⟩,⟨52010, by decide⟩,⟨52011, by decide⟩,⟨52012, by decide⟩,⟨52013, by decide⟩,⟨52014, by decide⟩,⟨52015, by decide⟩,⟨52016, by decide⟩,⟨52017, by decide⟩,⟨52018, by decide⟩]
def part6 : List (Fin 77381) := [⟨52019, by decide⟩,⟨52020, by decide⟩,⟨52021, by decide⟩,⟨52022, by decide⟩,⟨52023, by decide⟩,⟨52024, by decide⟩,⟨52025, by decide⟩,⟨52026, by decide⟩,⟨52027, by decide⟩,⟨52028, by decide⟩,⟨52029, by decide⟩,⟨52030, by decide⟩,⟨52031, by decide⟩,⟨52032, by decide⟩,⟨52033, by decide⟩,⟨52034, by decide⟩]
def part7 : List (Fin 77381) := [⟨52035, by decide⟩,⟨52036, by decide⟩,⟨52037, by decide⟩,⟨52038, by decide⟩,⟨52039, by decide⟩,⟨52040, by decide⟩,⟨52041, by decide⟩,⟨52042, by decide⟩,⟨52043, by decide⟩,⟨52044, by decide⟩,⟨52045, by decide⟩,⟨52046, by decide⟩,⟨52047, by decide⟩,⟨52048, by decide⟩,⟨52049, by decide⟩,⟨52050, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51923 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51923 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51923
