import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64323`: IDs 64323 … 64450

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64323 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64323
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64323, by decide⟩,⟨64324, by decide⟩,⟨64325, by decide⟩,⟨64326, by decide⟩,⟨64327, by decide⟩,⟨64328, by decide⟩,⟨64329, by decide⟩,⟨64330, by decide⟩,⟨64331, by decide⟩,⟨64332, by decide⟩,⟨64333, by decide⟩,⟨64334, by decide⟩,⟨64335, by decide⟩,⟨64336, by decide⟩,⟨64337, by decide⟩,⟨64338, by decide⟩]
def part1 : List (Fin 77381) := [⟨64339, by decide⟩,⟨64340, by decide⟩,⟨64341, by decide⟩,⟨64342, by decide⟩,⟨64343, by decide⟩,⟨64344, by decide⟩,⟨64345, by decide⟩,⟨64346, by decide⟩,⟨64347, by decide⟩,⟨64348, by decide⟩,⟨64349, by decide⟩,⟨64350, by decide⟩,⟨64351, by decide⟩,⟨64352, by decide⟩,⟨64353, by decide⟩,⟨64354, by decide⟩]
def part2 : List (Fin 77381) := [⟨64355, by decide⟩,⟨64356, by decide⟩,⟨64357, by decide⟩,⟨64358, by decide⟩,⟨64359, by decide⟩,⟨64360, by decide⟩,⟨64361, by decide⟩,⟨64362, by decide⟩,⟨64363, by decide⟩,⟨64364, by decide⟩,⟨64365, by decide⟩,⟨64366, by decide⟩,⟨64367, by decide⟩,⟨64368, by decide⟩,⟨64369, by decide⟩,⟨64370, by decide⟩]
def part3 : List (Fin 77381) := [⟨64371, by decide⟩,⟨64372, by decide⟩,⟨64373, by decide⟩,⟨64374, by decide⟩,⟨64375, by decide⟩,⟨64376, by decide⟩,⟨64377, by decide⟩,⟨64378, by decide⟩,⟨64379, by decide⟩,⟨64380, by decide⟩,⟨64381, by decide⟩,⟨64382, by decide⟩,⟨64383, by decide⟩,⟨64384, by decide⟩,⟨64385, by decide⟩,⟨64386, by decide⟩]
def part4 : List (Fin 77381) := [⟨64387, by decide⟩,⟨64388, by decide⟩,⟨64389, by decide⟩,⟨64390, by decide⟩,⟨64391, by decide⟩,⟨64392, by decide⟩,⟨64393, by decide⟩,⟨64394, by decide⟩,⟨64395, by decide⟩,⟨64396, by decide⟩,⟨64397, by decide⟩,⟨64398, by decide⟩,⟨64399, by decide⟩,⟨64400, by decide⟩,⟨64401, by decide⟩,⟨64402, by decide⟩]
def part5 : List (Fin 77381) := [⟨64403, by decide⟩,⟨64404, by decide⟩,⟨64405, by decide⟩,⟨64406, by decide⟩,⟨64407, by decide⟩,⟨64408, by decide⟩,⟨64409, by decide⟩,⟨64410, by decide⟩,⟨64411, by decide⟩,⟨64412, by decide⟩,⟨64413, by decide⟩,⟨64414, by decide⟩,⟨64415, by decide⟩,⟨64416, by decide⟩,⟨64417, by decide⟩,⟨64418, by decide⟩]
def part6 : List (Fin 77381) := [⟨64419, by decide⟩,⟨64420, by decide⟩,⟨64421, by decide⟩,⟨64422, by decide⟩,⟨64423, by decide⟩,⟨64424, by decide⟩,⟨64425, by decide⟩,⟨64426, by decide⟩,⟨64427, by decide⟩,⟨64428, by decide⟩,⟨64429, by decide⟩,⟨64430, by decide⟩,⟨64431, by decide⟩,⟨64432, by decide⟩,⟨64433, by decide⟩,⟨64434, by decide⟩]
def part7 : List (Fin 77381) := [⟨64435, by decide⟩,⟨64436, by decide⟩,⟨64437, by decide⟩,⟨64438, by decide⟩,⟨64439, by decide⟩,⟨64440, by decide⟩,⟨64441, by decide⟩,⟨64442, by decide⟩,⟨64443, by decide⟩,⟨64444, by decide⟩,⟨64445, by decide⟩,⟨64446, by decide⟩,⟨64447, by decide⟩,⟨64448, by decide⟩,⟨64449, by decide⟩,⟨64450, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64323 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64323 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64323
