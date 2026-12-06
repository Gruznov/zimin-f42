import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_37345`: IDs 37345 … 37410

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37345 66`, proved in 5 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_37345
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37345, by decide⟩,⟨37346, by decide⟩,⟨37347, by decide⟩,⟨37348, by decide⟩,⟨37349, by decide⟩,⟨37350, by decide⟩,⟨37351, by decide⟩,⟨37352, by decide⟩,⟨37353, by decide⟩,⟨37354, by decide⟩,⟨37355, by decide⟩,⟨37356, by decide⟩,⟨37357, by decide⟩,⟨37358, by decide⟩,⟨37359, by decide⟩,⟨37360, by decide⟩]
def part1 : List (Fin 77381) := [⟨37361, by decide⟩,⟨37362, by decide⟩,⟨37363, by decide⟩,⟨37364, by decide⟩,⟨37365, by decide⟩,⟨37366, by decide⟩,⟨37367, by decide⟩,⟨37368, by decide⟩,⟨37369, by decide⟩,⟨37370, by decide⟩,⟨37371, by decide⟩,⟨37372, by decide⟩,⟨37373, by decide⟩,⟨37374, by decide⟩,⟨37375, by decide⟩,⟨37376, by decide⟩]
def part2 : List (Fin 77381) := [⟨37377, by decide⟩,⟨37378, by decide⟩,⟨37379, by decide⟩,⟨37380, by decide⟩,⟨37381, by decide⟩,⟨37382, by decide⟩,⟨37383, by decide⟩,⟨37384, by decide⟩,⟨37385, by decide⟩,⟨37386, by decide⟩,⟨37387, by decide⟩,⟨37388, by decide⟩,⟨37389, by decide⟩,⟨37390, by decide⟩,⟨37391, by decide⟩,⟨37392, by decide⟩]
def part3 : List (Fin 77381) := [⟨37393, by decide⟩,⟨37394, by decide⟩,⟨37395, by decide⟩,⟨37396, by decide⟩,⟨37397, by decide⟩,⟨37398, by decide⟩,⟨37399, by decide⟩,⟨37400, by decide⟩,⟨37401, by decide⟩,⟨37402, by decide⟩,⟨37403, by decide⟩,⟨37404, by decide⟩,⟨37405, by decide⟩,⟨37406, by decide⟩,⟨37407, by decide⟩,⟨37408, by decide⟩]
def part4 : List (Fin 77381) := [⟨37409, by decide⟩,⟨37410, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ ([])))))
theorem parts_exact : allParts = blockIds 37345 66 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37345 66) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ ([])))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ ([]))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ ([])))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ ([]))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 ([])).mpr ⟨part4_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_37345
