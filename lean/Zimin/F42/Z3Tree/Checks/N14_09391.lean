import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09391`: IDs 9391 … 9518

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9391 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09391
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9391, by decide⟩,⟨9392, by decide⟩,⟨9393, by decide⟩,⟨9394, by decide⟩,⟨9395, by decide⟩,⟨9396, by decide⟩,⟨9397, by decide⟩,⟨9398, by decide⟩,⟨9399, by decide⟩,⟨9400, by decide⟩,⟨9401, by decide⟩,⟨9402, by decide⟩,⟨9403, by decide⟩,⟨9404, by decide⟩,⟨9405, by decide⟩,⟨9406, by decide⟩]
def part1 : List (Fin 77381) := [⟨9407, by decide⟩,⟨9408, by decide⟩,⟨9409, by decide⟩,⟨9410, by decide⟩,⟨9411, by decide⟩,⟨9412, by decide⟩,⟨9413, by decide⟩,⟨9414, by decide⟩,⟨9415, by decide⟩,⟨9416, by decide⟩,⟨9417, by decide⟩,⟨9418, by decide⟩,⟨9419, by decide⟩,⟨9420, by decide⟩,⟨9421, by decide⟩,⟨9422, by decide⟩]
def part2 : List (Fin 77381) := [⟨9423, by decide⟩,⟨9424, by decide⟩,⟨9425, by decide⟩,⟨9426, by decide⟩,⟨9427, by decide⟩,⟨9428, by decide⟩,⟨9429, by decide⟩,⟨9430, by decide⟩,⟨9431, by decide⟩,⟨9432, by decide⟩,⟨9433, by decide⟩,⟨9434, by decide⟩,⟨9435, by decide⟩,⟨9436, by decide⟩,⟨9437, by decide⟩,⟨9438, by decide⟩]
def part3 : List (Fin 77381) := [⟨9439, by decide⟩,⟨9440, by decide⟩,⟨9441, by decide⟩,⟨9442, by decide⟩,⟨9443, by decide⟩,⟨9444, by decide⟩,⟨9445, by decide⟩,⟨9446, by decide⟩,⟨9447, by decide⟩,⟨9448, by decide⟩,⟨9449, by decide⟩,⟨9450, by decide⟩,⟨9451, by decide⟩,⟨9452, by decide⟩,⟨9453, by decide⟩,⟨9454, by decide⟩]
def part4 : List (Fin 77381) := [⟨9455, by decide⟩,⟨9456, by decide⟩,⟨9457, by decide⟩,⟨9458, by decide⟩,⟨9459, by decide⟩,⟨9460, by decide⟩,⟨9461, by decide⟩,⟨9462, by decide⟩,⟨9463, by decide⟩,⟨9464, by decide⟩,⟨9465, by decide⟩,⟨9466, by decide⟩,⟨9467, by decide⟩,⟨9468, by decide⟩,⟨9469, by decide⟩,⟨9470, by decide⟩]
def part5 : List (Fin 77381) := [⟨9471, by decide⟩,⟨9472, by decide⟩,⟨9473, by decide⟩,⟨9474, by decide⟩,⟨9475, by decide⟩,⟨9476, by decide⟩,⟨9477, by decide⟩,⟨9478, by decide⟩,⟨9479, by decide⟩,⟨9480, by decide⟩,⟨9481, by decide⟩,⟨9482, by decide⟩,⟨9483, by decide⟩,⟨9484, by decide⟩,⟨9485, by decide⟩,⟨9486, by decide⟩]
def part6 : List (Fin 77381) := [⟨9487, by decide⟩,⟨9488, by decide⟩,⟨9489, by decide⟩,⟨9490, by decide⟩,⟨9491, by decide⟩,⟨9492, by decide⟩,⟨9493, by decide⟩,⟨9494, by decide⟩,⟨9495, by decide⟩,⟨9496, by decide⟩,⟨9497, by decide⟩,⟨9498, by decide⟩,⟨9499, by decide⟩,⟨9500, by decide⟩,⟨9501, by decide⟩,⟨9502, by decide⟩]
def part7 : List (Fin 77381) := [⟨9503, by decide⟩,⟨9504, by decide⟩,⟨9505, by decide⟩,⟨9506, by decide⟩,⟨9507, by decide⟩,⟨9508, by decide⟩,⟨9509, by decide⟩,⟨9510, by decide⟩,⟨9511, by decide⟩,⟨9512, by decide⟩,⟨9513, by decide⟩,⟨9514, by decide⟩,⟨9515, by decide⟩,⟨9516, by decide⟩,⟨9517, by decide⟩,⟨9518, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9391 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9391 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09391
