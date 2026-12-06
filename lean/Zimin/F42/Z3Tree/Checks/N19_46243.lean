import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_46243`: IDs 46243 … 46290

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46243 48`, proved in 3 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_46243
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46243, by decide⟩,⟨46244, by decide⟩,⟨46245, by decide⟩,⟨46246, by decide⟩,⟨46247, by decide⟩,⟨46248, by decide⟩,⟨46249, by decide⟩,⟨46250, by decide⟩,⟨46251, by decide⟩,⟨46252, by decide⟩,⟨46253, by decide⟩,⟨46254, by decide⟩,⟨46255, by decide⟩,⟨46256, by decide⟩,⟨46257, by decide⟩,⟨46258, by decide⟩]
def part1 : List (Fin 77381) := [⟨46259, by decide⟩,⟨46260, by decide⟩,⟨46261, by decide⟩,⟨46262, by decide⟩,⟨46263, by decide⟩,⟨46264, by decide⟩,⟨46265, by decide⟩,⟨46266, by decide⟩,⟨46267, by decide⟩,⟨46268, by decide⟩,⟨46269, by decide⟩,⟨46270, by decide⟩,⟨46271, by decide⟩,⟨46272, by decide⟩,⟨46273, by decide⟩,⟨46274, by decide⟩]
def part2 : List (Fin 77381) := [⟨46275, by decide⟩,⟨46276, by decide⟩,⟨46277, by decide⟩,⟨46278, by decide⟩,⟨46279, by decide⟩,⟨46280, by decide⟩,⟨46281, by decide⟩,⟨46282, by decide⟩,⟨46283, by decide⟩,⟨46284, by decide⟩,⟨46285, by decide⟩,⟨46286, by decide⟩,⟨46287, by decide⟩,⟨46288, by decide⟩,⟨46289, by decide⟩,⟨46290, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ ([])))
theorem parts_exact : allParts = blockIds 46243 48 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46243 48) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ ([])))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ ([]))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 ([])).mpr ⟨part2_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_46243
