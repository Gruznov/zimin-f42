import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29281`: IDs 29281 … 29408

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29281 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29281
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29281, by decide⟩,⟨29282, by decide⟩,⟨29283, by decide⟩,⟨29284, by decide⟩,⟨29285, by decide⟩,⟨29286, by decide⟩,⟨29287, by decide⟩,⟨29288, by decide⟩,⟨29289, by decide⟩,⟨29290, by decide⟩,⟨29291, by decide⟩,⟨29292, by decide⟩,⟨29293, by decide⟩,⟨29294, by decide⟩,⟨29295, by decide⟩,⟨29296, by decide⟩]
def part1 : List (Fin 77381) := [⟨29297, by decide⟩,⟨29298, by decide⟩,⟨29299, by decide⟩,⟨29300, by decide⟩,⟨29301, by decide⟩,⟨29302, by decide⟩,⟨29303, by decide⟩,⟨29304, by decide⟩,⟨29305, by decide⟩,⟨29306, by decide⟩,⟨29307, by decide⟩,⟨29308, by decide⟩,⟨29309, by decide⟩,⟨29310, by decide⟩,⟨29311, by decide⟩,⟨29312, by decide⟩]
def part2 : List (Fin 77381) := [⟨29313, by decide⟩,⟨29314, by decide⟩,⟨29315, by decide⟩,⟨29316, by decide⟩,⟨29317, by decide⟩,⟨29318, by decide⟩,⟨29319, by decide⟩,⟨29320, by decide⟩,⟨29321, by decide⟩,⟨29322, by decide⟩,⟨29323, by decide⟩,⟨29324, by decide⟩,⟨29325, by decide⟩,⟨29326, by decide⟩,⟨29327, by decide⟩,⟨29328, by decide⟩]
def part3 : List (Fin 77381) := [⟨29329, by decide⟩,⟨29330, by decide⟩,⟨29331, by decide⟩,⟨29332, by decide⟩,⟨29333, by decide⟩,⟨29334, by decide⟩,⟨29335, by decide⟩,⟨29336, by decide⟩,⟨29337, by decide⟩,⟨29338, by decide⟩,⟨29339, by decide⟩,⟨29340, by decide⟩,⟨29341, by decide⟩,⟨29342, by decide⟩,⟨29343, by decide⟩,⟨29344, by decide⟩]
def part4 : List (Fin 77381) := [⟨29345, by decide⟩,⟨29346, by decide⟩,⟨29347, by decide⟩,⟨29348, by decide⟩,⟨29349, by decide⟩,⟨29350, by decide⟩,⟨29351, by decide⟩,⟨29352, by decide⟩,⟨29353, by decide⟩,⟨29354, by decide⟩,⟨29355, by decide⟩,⟨29356, by decide⟩,⟨29357, by decide⟩,⟨29358, by decide⟩,⟨29359, by decide⟩,⟨29360, by decide⟩]
def part5 : List (Fin 77381) := [⟨29361, by decide⟩,⟨29362, by decide⟩,⟨29363, by decide⟩,⟨29364, by decide⟩,⟨29365, by decide⟩,⟨29366, by decide⟩,⟨29367, by decide⟩,⟨29368, by decide⟩,⟨29369, by decide⟩,⟨29370, by decide⟩,⟨29371, by decide⟩,⟨29372, by decide⟩,⟨29373, by decide⟩,⟨29374, by decide⟩,⟨29375, by decide⟩,⟨29376, by decide⟩]
def part6 : List (Fin 77381) := [⟨29377, by decide⟩,⟨29378, by decide⟩,⟨29379, by decide⟩,⟨29380, by decide⟩,⟨29381, by decide⟩,⟨29382, by decide⟩,⟨29383, by decide⟩,⟨29384, by decide⟩,⟨29385, by decide⟩,⟨29386, by decide⟩,⟨29387, by decide⟩,⟨29388, by decide⟩,⟨29389, by decide⟩,⟨29390, by decide⟩,⟨29391, by decide⟩,⟨29392, by decide⟩]
def part7 : List (Fin 77381) := [⟨29393, by decide⟩,⟨29394, by decide⟩,⟨29395, by decide⟩,⟨29396, by decide⟩,⟨29397, by decide⟩,⟨29398, by decide⟩,⟨29399, by decide⟩,⟨29400, by decide⟩,⟨29401, by decide⟩,⟨29402, by decide⟩,⟨29403, by decide⟩,⟨29404, by decide⟩,⟨29405, by decide⟩,⟨29406, by decide⟩,⟨29407, by decide⟩,⟨29408, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29281 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29281 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29281
