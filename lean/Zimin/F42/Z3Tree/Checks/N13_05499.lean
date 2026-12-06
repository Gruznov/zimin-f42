import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05499`: IDs 5499 … 5626

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5499 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05499
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5499, by decide⟩,⟨5500, by decide⟩,⟨5501, by decide⟩,⟨5502, by decide⟩,⟨5503, by decide⟩,⟨5504, by decide⟩,⟨5505, by decide⟩,⟨5506, by decide⟩,⟨5507, by decide⟩,⟨5508, by decide⟩,⟨5509, by decide⟩,⟨5510, by decide⟩,⟨5511, by decide⟩,⟨5512, by decide⟩,⟨5513, by decide⟩,⟨5514, by decide⟩]
def part1 : List (Fin 77381) := [⟨5515, by decide⟩,⟨5516, by decide⟩,⟨5517, by decide⟩,⟨5518, by decide⟩,⟨5519, by decide⟩,⟨5520, by decide⟩,⟨5521, by decide⟩,⟨5522, by decide⟩,⟨5523, by decide⟩,⟨5524, by decide⟩,⟨5525, by decide⟩,⟨5526, by decide⟩,⟨5527, by decide⟩,⟨5528, by decide⟩,⟨5529, by decide⟩,⟨5530, by decide⟩]
def part2 : List (Fin 77381) := [⟨5531, by decide⟩,⟨5532, by decide⟩,⟨5533, by decide⟩,⟨5534, by decide⟩,⟨5535, by decide⟩,⟨5536, by decide⟩,⟨5537, by decide⟩,⟨5538, by decide⟩,⟨5539, by decide⟩,⟨5540, by decide⟩,⟨5541, by decide⟩,⟨5542, by decide⟩,⟨5543, by decide⟩,⟨5544, by decide⟩,⟨5545, by decide⟩,⟨5546, by decide⟩]
def part3 : List (Fin 77381) := [⟨5547, by decide⟩,⟨5548, by decide⟩,⟨5549, by decide⟩,⟨5550, by decide⟩,⟨5551, by decide⟩,⟨5552, by decide⟩,⟨5553, by decide⟩,⟨5554, by decide⟩,⟨5555, by decide⟩,⟨5556, by decide⟩,⟨5557, by decide⟩,⟨5558, by decide⟩,⟨5559, by decide⟩,⟨5560, by decide⟩,⟨5561, by decide⟩,⟨5562, by decide⟩]
def part4 : List (Fin 77381) := [⟨5563, by decide⟩,⟨5564, by decide⟩,⟨5565, by decide⟩,⟨5566, by decide⟩,⟨5567, by decide⟩,⟨5568, by decide⟩,⟨5569, by decide⟩,⟨5570, by decide⟩,⟨5571, by decide⟩,⟨5572, by decide⟩,⟨5573, by decide⟩,⟨5574, by decide⟩,⟨5575, by decide⟩,⟨5576, by decide⟩,⟨5577, by decide⟩,⟨5578, by decide⟩]
def part5 : List (Fin 77381) := [⟨5579, by decide⟩,⟨5580, by decide⟩,⟨5581, by decide⟩,⟨5582, by decide⟩,⟨5583, by decide⟩,⟨5584, by decide⟩,⟨5585, by decide⟩,⟨5586, by decide⟩,⟨5587, by decide⟩,⟨5588, by decide⟩,⟨5589, by decide⟩,⟨5590, by decide⟩,⟨5591, by decide⟩,⟨5592, by decide⟩,⟨5593, by decide⟩,⟨5594, by decide⟩]
def part6 : List (Fin 77381) := [⟨5595, by decide⟩,⟨5596, by decide⟩,⟨5597, by decide⟩,⟨5598, by decide⟩,⟨5599, by decide⟩,⟨5600, by decide⟩,⟨5601, by decide⟩,⟨5602, by decide⟩,⟨5603, by decide⟩,⟨5604, by decide⟩,⟨5605, by decide⟩,⟨5606, by decide⟩,⟨5607, by decide⟩,⟨5608, by decide⟩,⟨5609, by decide⟩,⟨5610, by decide⟩]
def part7 : List (Fin 77381) := [⟨5611, by decide⟩,⟨5612, by decide⟩,⟨5613, by decide⟩,⟨5614, by decide⟩,⟨5615, by decide⟩,⟨5616, by decide⟩,⟨5617, by decide⟩,⟨5618, by decide⟩,⟨5619, by decide⟩,⟨5620, by decide⟩,⟨5621, by decide⟩,⟨5622, by decide⟩,⟨5623, by decide⟩,⟨5624, by decide⟩,⟨5625, by decide⟩,⟨5626, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5499 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5499 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05499
