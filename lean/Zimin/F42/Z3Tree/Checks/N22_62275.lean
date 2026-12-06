import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_62275`: IDs 62275 … 62402

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62275 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_62275
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62275, by decide⟩,⟨62276, by decide⟩,⟨62277, by decide⟩,⟨62278, by decide⟩,⟨62279, by decide⟩,⟨62280, by decide⟩,⟨62281, by decide⟩,⟨62282, by decide⟩,⟨62283, by decide⟩,⟨62284, by decide⟩,⟨62285, by decide⟩,⟨62286, by decide⟩,⟨62287, by decide⟩,⟨62288, by decide⟩,⟨62289, by decide⟩,⟨62290, by decide⟩]
def part1 : List (Fin 77381) := [⟨62291, by decide⟩,⟨62292, by decide⟩,⟨62293, by decide⟩,⟨62294, by decide⟩,⟨62295, by decide⟩,⟨62296, by decide⟩,⟨62297, by decide⟩,⟨62298, by decide⟩,⟨62299, by decide⟩,⟨62300, by decide⟩,⟨62301, by decide⟩,⟨62302, by decide⟩,⟨62303, by decide⟩,⟨62304, by decide⟩,⟨62305, by decide⟩,⟨62306, by decide⟩]
def part2 : List (Fin 77381) := [⟨62307, by decide⟩,⟨62308, by decide⟩,⟨62309, by decide⟩,⟨62310, by decide⟩,⟨62311, by decide⟩,⟨62312, by decide⟩,⟨62313, by decide⟩,⟨62314, by decide⟩,⟨62315, by decide⟩,⟨62316, by decide⟩,⟨62317, by decide⟩,⟨62318, by decide⟩,⟨62319, by decide⟩,⟨62320, by decide⟩,⟨62321, by decide⟩,⟨62322, by decide⟩]
def part3 : List (Fin 77381) := [⟨62323, by decide⟩,⟨62324, by decide⟩,⟨62325, by decide⟩,⟨62326, by decide⟩,⟨62327, by decide⟩,⟨62328, by decide⟩,⟨62329, by decide⟩,⟨62330, by decide⟩,⟨62331, by decide⟩,⟨62332, by decide⟩,⟨62333, by decide⟩,⟨62334, by decide⟩,⟨62335, by decide⟩,⟨62336, by decide⟩,⟨62337, by decide⟩,⟨62338, by decide⟩]
def part4 : List (Fin 77381) := [⟨62339, by decide⟩,⟨62340, by decide⟩,⟨62341, by decide⟩,⟨62342, by decide⟩,⟨62343, by decide⟩,⟨62344, by decide⟩,⟨62345, by decide⟩,⟨62346, by decide⟩,⟨62347, by decide⟩,⟨62348, by decide⟩,⟨62349, by decide⟩,⟨62350, by decide⟩,⟨62351, by decide⟩,⟨62352, by decide⟩,⟨62353, by decide⟩,⟨62354, by decide⟩]
def part5 : List (Fin 77381) := [⟨62355, by decide⟩,⟨62356, by decide⟩,⟨62357, by decide⟩,⟨62358, by decide⟩,⟨62359, by decide⟩,⟨62360, by decide⟩,⟨62361, by decide⟩,⟨62362, by decide⟩,⟨62363, by decide⟩,⟨62364, by decide⟩,⟨62365, by decide⟩,⟨62366, by decide⟩,⟨62367, by decide⟩,⟨62368, by decide⟩,⟨62369, by decide⟩,⟨62370, by decide⟩]
def part6 : List (Fin 77381) := [⟨62371, by decide⟩,⟨62372, by decide⟩,⟨62373, by decide⟩,⟨62374, by decide⟩,⟨62375, by decide⟩,⟨62376, by decide⟩,⟨62377, by decide⟩,⟨62378, by decide⟩,⟨62379, by decide⟩,⟨62380, by decide⟩,⟨62381, by decide⟩,⟨62382, by decide⟩,⟨62383, by decide⟩,⟨62384, by decide⟩,⟨62385, by decide⟩,⟨62386, by decide⟩]
def part7 : List (Fin 77381) := [⟨62387, by decide⟩,⟨62388, by decide⟩,⟨62389, by decide⟩,⟨62390, by decide⟩,⟨62391, by decide⟩,⟨62392, by decide⟩,⟨62393, by decide⟩,⟨62394, by decide⟩,⟨62395, by decide⟩,⟨62396, by decide⟩,⟨62397, by decide⟩,⟨62398, by decide⟩,⟨62399, by decide⟩,⟨62400, by decide⟩,⟨62401, by decide⟩,⟨62402, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62275 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62275 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_62275
