import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_62235`: IDs 62235 … 62274

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62235 40`, proved in 3 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_62235
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62235, by decide⟩,⟨62236, by decide⟩,⟨62237, by decide⟩,⟨62238, by decide⟩,⟨62239, by decide⟩,⟨62240, by decide⟩,⟨62241, by decide⟩,⟨62242, by decide⟩,⟨62243, by decide⟩,⟨62244, by decide⟩,⟨62245, by decide⟩,⟨62246, by decide⟩,⟨62247, by decide⟩,⟨62248, by decide⟩,⟨62249, by decide⟩,⟨62250, by decide⟩]
def part1 : List (Fin 77381) := [⟨62251, by decide⟩,⟨62252, by decide⟩,⟨62253, by decide⟩,⟨62254, by decide⟩,⟨62255, by decide⟩,⟨62256, by decide⟩,⟨62257, by decide⟩,⟨62258, by decide⟩,⟨62259, by decide⟩,⟨62260, by decide⟩,⟨62261, by decide⟩,⟨62262, by decide⟩,⟨62263, by decide⟩,⟨62264, by decide⟩,⟨62265, by decide⟩,⟨62266, by decide⟩]
def part2 : List (Fin 77381) := [⟨62267, by decide⟩,⟨62268, by decide⟩,⟨62269, by decide⟩,⟨62270, by decide⟩,⟨62271, by decide⟩,⟨62272, by decide⟩,⟨62273, by decide⟩,⟨62274, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ ([])))
theorem parts_exact : allParts = blockIds 62235 40 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62235 40) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ ([])))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ ([]))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 ([])).mpr ⟨part2_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_62235
