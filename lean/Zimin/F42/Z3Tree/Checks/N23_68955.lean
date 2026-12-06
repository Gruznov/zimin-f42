import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68955`: IDs 68955 … 69082

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68955 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68955
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68955, by decide⟩,⟨68956, by decide⟩,⟨68957, by decide⟩,⟨68958, by decide⟩,⟨68959, by decide⟩,⟨68960, by decide⟩,⟨68961, by decide⟩,⟨68962, by decide⟩,⟨68963, by decide⟩,⟨68964, by decide⟩,⟨68965, by decide⟩,⟨68966, by decide⟩,⟨68967, by decide⟩,⟨68968, by decide⟩,⟨68969, by decide⟩,⟨68970, by decide⟩]
def part1 : List (Fin 77381) := [⟨68971, by decide⟩,⟨68972, by decide⟩,⟨68973, by decide⟩,⟨68974, by decide⟩,⟨68975, by decide⟩,⟨68976, by decide⟩,⟨68977, by decide⟩,⟨68978, by decide⟩,⟨68979, by decide⟩,⟨68980, by decide⟩,⟨68981, by decide⟩,⟨68982, by decide⟩,⟨68983, by decide⟩,⟨68984, by decide⟩,⟨68985, by decide⟩,⟨68986, by decide⟩]
def part2 : List (Fin 77381) := [⟨68987, by decide⟩,⟨68988, by decide⟩,⟨68989, by decide⟩,⟨68990, by decide⟩,⟨68991, by decide⟩,⟨68992, by decide⟩,⟨68993, by decide⟩,⟨68994, by decide⟩,⟨68995, by decide⟩,⟨68996, by decide⟩,⟨68997, by decide⟩,⟨68998, by decide⟩,⟨68999, by decide⟩,⟨69000, by decide⟩,⟨69001, by decide⟩,⟨69002, by decide⟩]
def part3 : List (Fin 77381) := [⟨69003, by decide⟩,⟨69004, by decide⟩,⟨69005, by decide⟩,⟨69006, by decide⟩,⟨69007, by decide⟩,⟨69008, by decide⟩,⟨69009, by decide⟩,⟨69010, by decide⟩,⟨69011, by decide⟩,⟨69012, by decide⟩,⟨69013, by decide⟩,⟨69014, by decide⟩,⟨69015, by decide⟩,⟨69016, by decide⟩,⟨69017, by decide⟩,⟨69018, by decide⟩]
def part4 : List (Fin 77381) := [⟨69019, by decide⟩,⟨69020, by decide⟩,⟨69021, by decide⟩,⟨69022, by decide⟩,⟨69023, by decide⟩,⟨69024, by decide⟩,⟨69025, by decide⟩,⟨69026, by decide⟩,⟨69027, by decide⟩,⟨69028, by decide⟩,⟨69029, by decide⟩,⟨69030, by decide⟩,⟨69031, by decide⟩,⟨69032, by decide⟩,⟨69033, by decide⟩,⟨69034, by decide⟩]
def part5 : List (Fin 77381) := [⟨69035, by decide⟩,⟨69036, by decide⟩,⟨69037, by decide⟩,⟨69038, by decide⟩,⟨69039, by decide⟩,⟨69040, by decide⟩,⟨69041, by decide⟩,⟨69042, by decide⟩,⟨69043, by decide⟩,⟨69044, by decide⟩,⟨69045, by decide⟩,⟨69046, by decide⟩,⟨69047, by decide⟩,⟨69048, by decide⟩,⟨69049, by decide⟩,⟨69050, by decide⟩]
def part6 : List (Fin 77381) := [⟨69051, by decide⟩,⟨69052, by decide⟩,⟨69053, by decide⟩,⟨69054, by decide⟩,⟨69055, by decide⟩,⟨69056, by decide⟩,⟨69057, by decide⟩,⟨69058, by decide⟩,⟨69059, by decide⟩,⟨69060, by decide⟩,⟨69061, by decide⟩,⟨69062, by decide⟩,⟨69063, by decide⟩,⟨69064, by decide⟩,⟨69065, by decide⟩,⟨69066, by decide⟩]
def part7 : List (Fin 77381) := [⟨69067, by decide⟩,⟨69068, by decide⟩,⟨69069, by decide⟩,⟨69070, by decide⟩,⟨69071, by decide⟩,⟨69072, by decide⟩,⟨69073, by decide⟩,⟨69074, by decide⟩,⟨69075, by decide⟩,⟨69076, by decide⟩,⟨69077, by decide⟩,⟨69078, by decide⟩,⟨69079, by decide⟩,⟨69080, by decide⟩,⟨69081, by decide⟩,⟨69082, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68955 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68955 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68955
