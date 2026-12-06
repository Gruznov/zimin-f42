import Zimin.F42.Z3Full.Table303

/-!
# Z3Full — node checks `Node28`: IDs 77333 … 77380

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over
`blockIds 77333 48`, proved in 3 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Node28
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨77333, by decide⟩,⟨77334, by decide⟩,⟨77335, by decide⟩,⟨77336, by decide⟩,⟨77337, by decide⟩,⟨77338, by decide⟩,⟨77339, by decide⟩,⟨77340, by decide⟩,⟨77341, by decide⟩,⟨77342, by decide⟩,⟨77343, by decide⟩,⟨77344, by decide⟩,⟨77345, by decide⟩,⟨77346, by decide⟩,⟨77347, by decide⟩,⟨77348, by decide⟩]
def part1 : List (Fin 77381) := [⟨77349, by decide⟩,⟨77350, by decide⟩,⟨77351, by decide⟩,⟨77352, by decide⟩,⟨77353, by decide⟩,⟨77354, by decide⟩,⟨77355, by decide⟩,⟨77356, by decide⟩,⟨77357, by decide⟩,⟨77358, by decide⟩,⟨77359, by decide⟩,⟨77360, by decide⟩,⟨77361, by decide⟩,⟨77362, by decide⟩,⟨77363, by decide⟩,⟨77364, by decide⟩]
def part2 : List (Fin 77381) := [⟨77365, by decide⟩,⟨77366, by decide⟩,⟨77367, by decide⟩,⟨77368, by decide⟩,⟨77369, by decide⟩,⟨77370, by decide⟩,⟨77371, by decide⟩,⟨77372, by decide⟩,⟨77373, by decide⟩,⟨77374, by decide⟩,⟨77375, by decide⟩,⟨77376, by decide⟩,⟨77377, by decide⟩,⟨77378, by decide⟩,⟨77379, by decide⟩,⟨77380, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ ([])))
theorem parts_exact : allParts = blockIds 77333 48 := by decide
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 77333 48) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ ([])))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ ([]))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 ([])).mpr ⟨part2_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩
end Zimin.F42.Z3Full.Checks.Node28
