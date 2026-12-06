import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64963`: IDs 64963 … 65090

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64963 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64963
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64963, by decide⟩,⟨64964, by decide⟩,⟨64965, by decide⟩,⟨64966, by decide⟩,⟨64967, by decide⟩,⟨64968, by decide⟩,⟨64969, by decide⟩,⟨64970, by decide⟩,⟨64971, by decide⟩,⟨64972, by decide⟩,⟨64973, by decide⟩,⟨64974, by decide⟩,⟨64975, by decide⟩,⟨64976, by decide⟩,⟨64977, by decide⟩,⟨64978, by decide⟩]
def part1 : List (Fin 77381) := [⟨64979, by decide⟩,⟨64980, by decide⟩,⟨64981, by decide⟩,⟨64982, by decide⟩,⟨64983, by decide⟩,⟨64984, by decide⟩,⟨64985, by decide⟩,⟨64986, by decide⟩,⟨64987, by decide⟩,⟨64988, by decide⟩,⟨64989, by decide⟩,⟨64990, by decide⟩,⟨64991, by decide⟩,⟨64992, by decide⟩,⟨64993, by decide⟩,⟨64994, by decide⟩]
def part2 : List (Fin 77381) := [⟨64995, by decide⟩,⟨64996, by decide⟩,⟨64997, by decide⟩,⟨64998, by decide⟩,⟨64999, by decide⟩,⟨65000, by decide⟩,⟨65001, by decide⟩,⟨65002, by decide⟩,⟨65003, by decide⟩,⟨65004, by decide⟩,⟨65005, by decide⟩,⟨65006, by decide⟩,⟨65007, by decide⟩,⟨65008, by decide⟩,⟨65009, by decide⟩,⟨65010, by decide⟩]
def part3 : List (Fin 77381) := [⟨65011, by decide⟩,⟨65012, by decide⟩,⟨65013, by decide⟩,⟨65014, by decide⟩,⟨65015, by decide⟩,⟨65016, by decide⟩,⟨65017, by decide⟩,⟨65018, by decide⟩,⟨65019, by decide⟩,⟨65020, by decide⟩,⟨65021, by decide⟩,⟨65022, by decide⟩,⟨65023, by decide⟩,⟨65024, by decide⟩,⟨65025, by decide⟩,⟨65026, by decide⟩]
def part4 : List (Fin 77381) := [⟨65027, by decide⟩,⟨65028, by decide⟩,⟨65029, by decide⟩,⟨65030, by decide⟩,⟨65031, by decide⟩,⟨65032, by decide⟩,⟨65033, by decide⟩,⟨65034, by decide⟩,⟨65035, by decide⟩,⟨65036, by decide⟩,⟨65037, by decide⟩,⟨65038, by decide⟩,⟨65039, by decide⟩,⟨65040, by decide⟩,⟨65041, by decide⟩,⟨65042, by decide⟩]
def part5 : List (Fin 77381) := [⟨65043, by decide⟩,⟨65044, by decide⟩,⟨65045, by decide⟩,⟨65046, by decide⟩,⟨65047, by decide⟩,⟨65048, by decide⟩,⟨65049, by decide⟩,⟨65050, by decide⟩,⟨65051, by decide⟩,⟨65052, by decide⟩,⟨65053, by decide⟩,⟨65054, by decide⟩,⟨65055, by decide⟩,⟨65056, by decide⟩,⟨65057, by decide⟩,⟨65058, by decide⟩]
def part6 : List (Fin 77381) := [⟨65059, by decide⟩,⟨65060, by decide⟩,⟨65061, by decide⟩,⟨65062, by decide⟩,⟨65063, by decide⟩,⟨65064, by decide⟩,⟨65065, by decide⟩,⟨65066, by decide⟩,⟨65067, by decide⟩,⟨65068, by decide⟩,⟨65069, by decide⟩,⟨65070, by decide⟩,⟨65071, by decide⟩,⟨65072, by decide⟩,⟨65073, by decide⟩,⟨65074, by decide⟩]
def part7 : List (Fin 77381) := [⟨65075, by decide⟩,⟨65076, by decide⟩,⟨65077, by decide⟩,⟨65078, by decide⟩,⟨65079, by decide⟩,⟨65080, by decide⟩,⟨65081, by decide⟩,⟨65082, by decide⟩,⟨65083, by decide⟩,⟨65084, by decide⟩,⟨65085, by decide⟩,⟨65086, by decide⟩,⟨65087, by decide⟩,⟨65088, by decide⟩,⟨65089, by decide⟩,⟨65090, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64963 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64963 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64963
