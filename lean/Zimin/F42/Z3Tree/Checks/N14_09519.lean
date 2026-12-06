import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09519`: IDs 9519 … 9646

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9519 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09519
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9519, by decide⟩,⟨9520, by decide⟩,⟨9521, by decide⟩,⟨9522, by decide⟩,⟨9523, by decide⟩,⟨9524, by decide⟩,⟨9525, by decide⟩,⟨9526, by decide⟩,⟨9527, by decide⟩,⟨9528, by decide⟩,⟨9529, by decide⟩,⟨9530, by decide⟩,⟨9531, by decide⟩,⟨9532, by decide⟩,⟨9533, by decide⟩,⟨9534, by decide⟩]
def part1 : List (Fin 77381) := [⟨9535, by decide⟩,⟨9536, by decide⟩,⟨9537, by decide⟩,⟨9538, by decide⟩,⟨9539, by decide⟩,⟨9540, by decide⟩,⟨9541, by decide⟩,⟨9542, by decide⟩,⟨9543, by decide⟩,⟨9544, by decide⟩,⟨9545, by decide⟩,⟨9546, by decide⟩,⟨9547, by decide⟩,⟨9548, by decide⟩,⟨9549, by decide⟩,⟨9550, by decide⟩]
def part2 : List (Fin 77381) := [⟨9551, by decide⟩,⟨9552, by decide⟩,⟨9553, by decide⟩,⟨9554, by decide⟩,⟨9555, by decide⟩,⟨9556, by decide⟩,⟨9557, by decide⟩,⟨9558, by decide⟩,⟨9559, by decide⟩,⟨9560, by decide⟩,⟨9561, by decide⟩,⟨9562, by decide⟩,⟨9563, by decide⟩,⟨9564, by decide⟩,⟨9565, by decide⟩,⟨9566, by decide⟩]
def part3 : List (Fin 77381) := [⟨9567, by decide⟩,⟨9568, by decide⟩,⟨9569, by decide⟩,⟨9570, by decide⟩,⟨9571, by decide⟩,⟨9572, by decide⟩,⟨9573, by decide⟩,⟨9574, by decide⟩,⟨9575, by decide⟩,⟨9576, by decide⟩,⟨9577, by decide⟩,⟨9578, by decide⟩,⟨9579, by decide⟩,⟨9580, by decide⟩,⟨9581, by decide⟩,⟨9582, by decide⟩]
def part4 : List (Fin 77381) := [⟨9583, by decide⟩,⟨9584, by decide⟩,⟨9585, by decide⟩,⟨9586, by decide⟩,⟨9587, by decide⟩,⟨9588, by decide⟩,⟨9589, by decide⟩,⟨9590, by decide⟩,⟨9591, by decide⟩,⟨9592, by decide⟩,⟨9593, by decide⟩,⟨9594, by decide⟩,⟨9595, by decide⟩,⟨9596, by decide⟩,⟨9597, by decide⟩,⟨9598, by decide⟩]
def part5 : List (Fin 77381) := [⟨9599, by decide⟩,⟨9600, by decide⟩,⟨9601, by decide⟩,⟨9602, by decide⟩,⟨9603, by decide⟩,⟨9604, by decide⟩,⟨9605, by decide⟩,⟨9606, by decide⟩,⟨9607, by decide⟩,⟨9608, by decide⟩,⟨9609, by decide⟩,⟨9610, by decide⟩,⟨9611, by decide⟩,⟨9612, by decide⟩,⟨9613, by decide⟩,⟨9614, by decide⟩]
def part6 : List (Fin 77381) := [⟨9615, by decide⟩,⟨9616, by decide⟩,⟨9617, by decide⟩,⟨9618, by decide⟩,⟨9619, by decide⟩,⟨9620, by decide⟩,⟨9621, by decide⟩,⟨9622, by decide⟩,⟨9623, by decide⟩,⟨9624, by decide⟩,⟨9625, by decide⟩,⟨9626, by decide⟩,⟨9627, by decide⟩,⟨9628, by decide⟩,⟨9629, by decide⟩,⟨9630, by decide⟩]
def part7 : List (Fin 77381) := [⟨9631, by decide⟩,⟨9632, by decide⟩,⟨9633, by decide⟩,⟨9634, by decide⟩,⟨9635, by decide⟩,⟨9636, by decide⟩,⟨9637, by decide⟩,⟨9638, by decide⟩,⟨9639, by decide⟩,⟨9640, by decide⟩,⟨9641, by decide⟩,⟨9642, by decide⟩,⟨9643, by decide⟩,⟨9644, by decide⟩,⟨9645, by decide⟩,⟨9646, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9519 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9519 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09519
