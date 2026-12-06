import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29025`: IDs 29025 … 29152

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29025 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29025
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29025, by decide⟩,⟨29026, by decide⟩,⟨29027, by decide⟩,⟨29028, by decide⟩,⟨29029, by decide⟩,⟨29030, by decide⟩,⟨29031, by decide⟩,⟨29032, by decide⟩,⟨29033, by decide⟩,⟨29034, by decide⟩,⟨29035, by decide⟩,⟨29036, by decide⟩,⟨29037, by decide⟩,⟨29038, by decide⟩,⟨29039, by decide⟩,⟨29040, by decide⟩]
def part1 : List (Fin 77381) := [⟨29041, by decide⟩,⟨29042, by decide⟩,⟨29043, by decide⟩,⟨29044, by decide⟩,⟨29045, by decide⟩,⟨29046, by decide⟩,⟨29047, by decide⟩,⟨29048, by decide⟩,⟨29049, by decide⟩,⟨29050, by decide⟩,⟨29051, by decide⟩,⟨29052, by decide⟩,⟨29053, by decide⟩,⟨29054, by decide⟩,⟨29055, by decide⟩,⟨29056, by decide⟩]
def part2 : List (Fin 77381) := [⟨29057, by decide⟩,⟨29058, by decide⟩,⟨29059, by decide⟩,⟨29060, by decide⟩,⟨29061, by decide⟩,⟨29062, by decide⟩,⟨29063, by decide⟩,⟨29064, by decide⟩,⟨29065, by decide⟩,⟨29066, by decide⟩,⟨29067, by decide⟩,⟨29068, by decide⟩,⟨29069, by decide⟩,⟨29070, by decide⟩,⟨29071, by decide⟩,⟨29072, by decide⟩]
def part3 : List (Fin 77381) := [⟨29073, by decide⟩,⟨29074, by decide⟩,⟨29075, by decide⟩,⟨29076, by decide⟩,⟨29077, by decide⟩,⟨29078, by decide⟩,⟨29079, by decide⟩,⟨29080, by decide⟩,⟨29081, by decide⟩,⟨29082, by decide⟩,⟨29083, by decide⟩,⟨29084, by decide⟩,⟨29085, by decide⟩,⟨29086, by decide⟩,⟨29087, by decide⟩,⟨29088, by decide⟩]
def part4 : List (Fin 77381) := [⟨29089, by decide⟩,⟨29090, by decide⟩,⟨29091, by decide⟩,⟨29092, by decide⟩,⟨29093, by decide⟩,⟨29094, by decide⟩,⟨29095, by decide⟩,⟨29096, by decide⟩,⟨29097, by decide⟩,⟨29098, by decide⟩,⟨29099, by decide⟩,⟨29100, by decide⟩,⟨29101, by decide⟩,⟨29102, by decide⟩,⟨29103, by decide⟩,⟨29104, by decide⟩]
def part5 : List (Fin 77381) := [⟨29105, by decide⟩,⟨29106, by decide⟩,⟨29107, by decide⟩,⟨29108, by decide⟩,⟨29109, by decide⟩,⟨29110, by decide⟩,⟨29111, by decide⟩,⟨29112, by decide⟩,⟨29113, by decide⟩,⟨29114, by decide⟩,⟨29115, by decide⟩,⟨29116, by decide⟩,⟨29117, by decide⟩,⟨29118, by decide⟩,⟨29119, by decide⟩,⟨29120, by decide⟩]
def part6 : List (Fin 77381) := [⟨29121, by decide⟩,⟨29122, by decide⟩,⟨29123, by decide⟩,⟨29124, by decide⟩,⟨29125, by decide⟩,⟨29126, by decide⟩,⟨29127, by decide⟩,⟨29128, by decide⟩,⟨29129, by decide⟩,⟨29130, by decide⟩,⟨29131, by decide⟩,⟨29132, by decide⟩,⟨29133, by decide⟩,⟨29134, by decide⟩,⟨29135, by decide⟩,⟨29136, by decide⟩]
def part7 : List (Fin 77381) := [⟨29137, by decide⟩,⟨29138, by decide⟩,⟨29139, by decide⟩,⟨29140, by decide⟩,⟨29141, by decide⟩,⟨29142, by decide⟩,⟨29143, by decide⟩,⟨29144, by decide⟩,⟨29145, by decide⟩,⟨29146, by decide⟩,⟨29147, by decide⟩,⟨29148, by decide⟩,⟨29149, by decide⟩,⟨29150, by decide⟩,⟨29151, by decide⟩,⟨29152, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29025 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29025 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29025
