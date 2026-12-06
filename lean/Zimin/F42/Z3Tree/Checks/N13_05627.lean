import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05627`: IDs 5627 … 5754

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5627 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05627
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5627, by decide⟩,⟨5628, by decide⟩,⟨5629, by decide⟩,⟨5630, by decide⟩,⟨5631, by decide⟩,⟨5632, by decide⟩,⟨5633, by decide⟩,⟨5634, by decide⟩,⟨5635, by decide⟩,⟨5636, by decide⟩,⟨5637, by decide⟩,⟨5638, by decide⟩,⟨5639, by decide⟩,⟨5640, by decide⟩,⟨5641, by decide⟩,⟨5642, by decide⟩]
def part1 : List (Fin 77381) := [⟨5643, by decide⟩,⟨5644, by decide⟩,⟨5645, by decide⟩,⟨5646, by decide⟩,⟨5647, by decide⟩,⟨5648, by decide⟩,⟨5649, by decide⟩,⟨5650, by decide⟩,⟨5651, by decide⟩,⟨5652, by decide⟩,⟨5653, by decide⟩,⟨5654, by decide⟩,⟨5655, by decide⟩,⟨5656, by decide⟩,⟨5657, by decide⟩,⟨5658, by decide⟩]
def part2 : List (Fin 77381) := [⟨5659, by decide⟩,⟨5660, by decide⟩,⟨5661, by decide⟩,⟨5662, by decide⟩,⟨5663, by decide⟩,⟨5664, by decide⟩,⟨5665, by decide⟩,⟨5666, by decide⟩,⟨5667, by decide⟩,⟨5668, by decide⟩,⟨5669, by decide⟩,⟨5670, by decide⟩,⟨5671, by decide⟩,⟨5672, by decide⟩,⟨5673, by decide⟩,⟨5674, by decide⟩]
def part3 : List (Fin 77381) := [⟨5675, by decide⟩,⟨5676, by decide⟩,⟨5677, by decide⟩,⟨5678, by decide⟩,⟨5679, by decide⟩,⟨5680, by decide⟩,⟨5681, by decide⟩,⟨5682, by decide⟩,⟨5683, by decide⟩,⟨5684, by decide⟩,⟨5685, by decide⟩,⟨5686, by decide⟩,⟨5687, by decide⟩,⟨5688, by decide⟩,⟨5689, by decide⟩,⟨5690, by decide⟩]
def part4 : List (Fin 77381) := [⟨5691, by decide⟩,⟨5692, by decide⟩,⟨5693, by decide⟩,⟨5694, by decide⟩,⟨5695, by decide⟩,⟨5696, by decide⟩,⟨5697, by decide⟩,⟨5698, by decide⟩,⟨5699, by decide⟩,⟨5700, by decide⟩,⟨5701, by decide⟩,⟨5702, by decide⟩,⟨5703, by decide⟩,⟨5704, by decide⟩,⟨5705, by decide⟩,⟨5706, by decide⟩]
def part5 : List (Fin 77381) := [⟨5707, by decide⟩,⟨5708, by decide⟩,⟨5709, by decide⟩,⟨5710, by decide⟩,⟨5711, by decide⟩,⟨5712, by decide⟩,⟨5713, by decide⟩,⟨5714, by decide⟩,⟨5715, by decide⟩,⟨5716, by decide⟩,⟨5717, by decide⟩,⟨5718, by decide⟩,⟨5719, by decide⟩,⟨5720, by decide⟩,⟨5721, by decide⟩,⟨5722, by decide⟩]
def part6 : List (Fin 77381) := [⟨5723, by decide⟩,⟨5724, by decide⟩,⟨5725, by decide⟩,⟨5726, by decide⟩,⟨5727, by decide⟩,⟨5728, by decide⟩,⟨5729, by decide⟩,⟨5730, by decide⟩,⟨5731, by decide⟩,⟨5732, by decide⟩,⟨5733, by decide⟩,⟨5734, by decide⟩,⟨5735, by decide⟩,⟨5736, by decide⟩,⟨5737, by decide⟩,⟨5738, by decide⟩]
def part7 : List (Fin 77381) := [⟨5739, by decide⟩,⟨5740, by decide⟩,⟨5741, by decide⟩,⟨5742, by decide⟩,⟨5743, by decide⟩,⟨5744, by decide⟩,⟨5745, by decide⟩,⟨5746, by decide⟩,⟨5747, by decide⟩,⟨5748, by decide⟩,⟨5749, by decide⟩,⟨5750, by decide⟩,⟨5751, by decide⟩,⟨5752, by decide⟩,⟨5753, by decide⟩,⟨5754, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5627 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5627 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05627
