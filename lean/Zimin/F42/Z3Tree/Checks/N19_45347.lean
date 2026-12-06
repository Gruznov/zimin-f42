import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45347`: IDs 45347 … 45474

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45347 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45347
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45347, by decide⟩,⟨45348, by decide⟩,⟨45349, by decide⟩,⟨45350, by decide⟩,⟨45351, by decide⟩,⟨45352, by decide⟩,⟨45353, by decide⟩,⟨45354, by decide⟩,⟨45355, by decide⟩,⟨45356, by decide⟩,⟨45357, by decide⟩,⟨45358, by decide⟩,⟨45359, by decide⟩,⟨45360, by decide⟩,⟨45361, by decide⟩,⟨45362, by decide⟩]
def part1 : List (Fin 77381) := [⟨45363, by decide⟩,⟨45364, by decide⟩,⟨45365, by decide⟩,⟨45366, by decide⟩,⟨45367, by decide⟩,⟨45368, by decide⟩,⟨45369, by decide⟩,⟨45370, by decide⟩,⟨45371, by decide⟩,⟨45372, by decide⟩,⟨45373, by decide⟩,⟨45374, by decide⟩,⟨45375, by decide⟩,⟨45376, by decide⟩,⟨45377, by decide⟩,⟨45378, by decide⟩]
def part2 : List (Fin 77381) := [⟨45379, by decide⟩,⟨45380, by decide⟩,⟨45381, by decide⟩,⟨45382, by decide⟩,⟨45383, by decide⟩,⟨45384, by decide⟩,⟨45385, by decide⟩,⟨45386, by decide⟩,⟨45387, by decide⟩,⟨45388, by decide⟩,⟨45389, by decide⟩,⟨45390, by decide⟩,⟨45391, by decide⟩,⟨45392, by decide⟩,⟨45393, by decide⟩,⟨45394, by decide⟩]
def part3 : List (Fin 77381) := [⟨45395, by decide⟩,⟨45396, by decide⟩,⟨45397, by decide⟩,⟨45398, by decide⟩,⟨45399, by decide⟩,⟨45400, by decide⟩,⟨45401, by decide⟩,⟨45402, by decide⟩,⟨45403, by decide⟩,⟨45404, by decide⟩,⟨45405, by decide⟩,⟨45406, by decide⟩,⟨45407, by decide⟩,⟨45408, by decide⟩,⟨45409, by decide⟩,⟨45410, by decide⟩]
def part4 : List (Fin 77381) := [⟨45411, by decide⟩,⟨45412, by decide⟩,⟨45413, by decide⟩,⟨45414, by decide⟩,⟨45415, by decide⟩,⟨45416, by decide⟩,⟨45417, by decide⟩,⟨45418, by decide⟩,⟨45419, by decide⟩,⟨45420, by decide⟩,⟨45421, by decide⟩,⟨45422, by decide⟩,⟨45423, by decide⟩,⟨45424, by decide⟩,⟨45425, by decide⟩,⟨45426, by decide⟩]
def part5 : List (Fin 77381) := [⟨45427, by decide⟩,⟨45428, by decide⟩,⟨45429, by decide⟩,⟨45430, by decide⟩,⟨45431, by decide⟩,⟨45432, by decide⟩,⟨45433, by decide⟩,⟨45434, by decide⟩,⟨45435, by decide⟩,⟨45436, by decide⟩,⟨45437, by decide⟩,⟨45438, by decide⟩,⟨45439, by decide⟩,⟨45440, by decide⟩,⟨45441, by decide⟩,⟨45442, by decide⟩]
def part6 : List (Fin 77381) := [⟨45443, by decide⟩,⟨45444, by decide⟩,⟨45445, by decide⟩,⟨45446, by decide⟩,⟨45447, by decide⟩,⟨45448, by decide⟩,⟨45449, by decide⟩,⟨45450, by decide⟩,⟨45451, by decide⟩,⟨45452, by decide⟩,⟨45453, by decide⟩,⟨45454, by decide⟩,⟨45455, by decide⟩,⟨45456, by decide⟩,⟨45457, by decide⟩,⟨45458, by decide⟩]
def part7 : List (Fin 77381) := [⟨45459, by decide⟩,⟨45460, by decide⟩,⟨45461, by decide⟩,⟨45462, by decide⟩,⟨45463, by decide⟩,⟨45464, by decide⟩,⟨45465, by decide⟩,⟨45466, by decide⟩,⟨45467, by decide⟩,⟨45468, by decide⟩,⟨45469, by decide⟩,⟨45470, by decide⟩,⟨45471, by decide⟩,⟨45472, by decide⟩,⟨45473, by decide⟩,⟨45474, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45347 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45347 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45347
