import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44963`: IDs 44963 … 45090

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44963 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44963
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44963, by decide⟩,⟨44964, by decide⟩,⟨44965, by decide⟩,⟨44966, by decide⟩,⟨44967, by decide⟩,⟨44968, by decide⟩,⟨44969, by decide⟩,⟨44970, by decide⟩,⟨44971, by decide⟩,⟨44972, by decide⟩,⟨44973, by decide⟩,⟨44974, by decide⟩,⟨44975, by decide⟩,⟨44976, by decide⟩,⟨44977, by decide⟩,⟨44978, by decide⟩]
def part1 : List (Fin 77381) := [⟨44979, by decide⟩,⟨44980, by decide⟩,⟨44981, by decide⟩,⟨44982, by decide⟩,⟨44983, by decide⟩,⟨44984, by decide⟩,⟨44985, by decide⟩,⟨44986, by decide⟩,⟨44987, by decide⟩,⟨44988, by decide⟩,⟨44989, by decide⟩,⟨44990, by decide⟩,⟨44991, by decide⟩,⟨44992, by decide⟩,⟨44993, by decide⟩,⟨44994, by decide⟩]
def part2 : List (Fin 77381) := [⟨44995, by decide⟩,⟨44996, by decide⟩,⟨44997, by decide⟩,⟨44998, by decide⟩,⟨44999, by decide⟩,⟨45000, by decide⟩,⟨45001, by decide⟩,⟨45002, by decide⟩,⟨45003, by decide⟩,⟨45004, by decide⟩,⟨45005, by decide⟩,⟨45006, by decide⟩,⟨45007, by decide⟩,⟨45008, by decide⟩,⟨45009, by decide⟩,⟨45010, by decide⟩]
def part3 : List (Fin 77381) := [⟨45011, by decide⟩,⟨45012, by decide⟩,⟨45013, by decide⟩,⟨45014, by decide⟩,⟨45015, by decide⟩,⟨45016, by decide⟩,⟨45017, by decide⟩,⟨45018, by decide⟩,⟨45019, by decide⟩,⟨45020, by decide⟩,⟨45021, by decide⟩,⟨45022, by decide⟩,⟨45023, by decide⟩,⟨45024, by decide⟩,⟨45025, by decide⟩,⟨45026, by decide⟩]
def part4 : List (Fin 77381) := [⟨45027, by decide⟩,⟨45028, by decide⟩,⟨45029, by decide⟩,⟨45030, by decide⟩,⟨45031, by decide⟩,⟨45032, by decide⟩,⟨45033, by decide⟩,⟨45034, by decide⟩,⟨45035, by decide⟩,⟨45036, by decide⟩,⟨45037, by decide⟩,⟨45038, by decide⟩,⟨45039, by decide⟩,⟨45040, by decide⟩,⟨45041, by decide⟩,⟨45042, by decide⟩]
def part5 : List (Fin 77381) := [⟨45043, by decide⟩,⟨45044, by decide⟩,⟨45045, by decide⟩,⟨45046, by decide⟩,⟨45047, by decide⟩,⟨45048, by decide⟩,⟨45049, by decide⟩,⟨45050, by decide⟩,⟨45051, by decide⟩,⟨45052, by decide⟩,⟨45053, by decide⟩,⟨45054, by decide⟩,⟨45055, by decide⟩,⟨45056, by decide⟩,⟨45057, by decide⟩,⟨45058, by decide⟩]
def part6 : List (Fin 77381) := [⟨45059, by decide⟩,⟨45060, by decide⟩,⟨45061, by decide⟩,⟨45062, by decide⟩,⟨45063, by decide⟩,⟨45064, by decide⟩,⟨45065, by decide⟩,⟨45066, by decide⟩,⟨45067, by decide⟩,⟨45068, by decide⟩,⟨45069, by decide⟩,⟨45070, by decide⟩,⟨45071, by decide⟩,⟨45072, by decide⟩,⟨45073, by decide⟩,⟨45074, by decide⟩]
def part7 : List (Fin 77381) := [⟨45075, by decide⟩,⟨45076, by decide⟩,⟨45077, by decide⟩,⟨45078, by decide⟩,⟨45079, by decide⟩,⟨45080, by decide⟩,⟨45081, by decide⟩,⟨45082, by decide⟩,⟨45083, by decide⟩,⟨45084, by decide⟩,⟨45085, by decide⟩,⟨45086, by decide⟩,⟨45087, by decide⟩,⟨45088, by decide⟩,⟨45089, by decide⟩,⟨45090, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44963 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44963 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44963
