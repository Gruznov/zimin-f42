import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05371`: IDs 5371 … 5498

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5371 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05371
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5371, by decide⟩,⟨5372, by decide⟩,⟨5373, by decide⟩,⟨5374, by decide⟩,⟨5375, by decide⟩,⟨5376, by decide⟩,⟨5377, by decide⟩,⟨5378, by decide⟩,⟨5379, by decide⟩,⟨5380, by decide⟩,⟨5381, by decide⟩,⟨5382, by decide⟩,⟨5383, by decide⟩,⟨5384, by decide⟩,⟨5385, by decide⟩,⟨5386, by decide⟩]
def part1 : List (Fin 77381) := [⟨5387, by decide⟩,⟨5388, by decide⟩,⟨5389, by decide⟩,⟨5390, by decide⟩,⟨5391, by decide⟩,⟨5392, by decide⟩,⟨5393, by decide⟩,⟨5394, by decide⟩,⟨5395, by decide⟩,⟨5396, by decide⟩,⟨5397, by decide⟩,⟨5398, by decide⟩,⟨5399, by decide⟩,⟨5400, by decide⟩,⟨5401, by decide⟩,⟨5402, by decide⟩]
def part2 : List (Fin 77381) := [⟨5403, by decide⟩,⟨5404, by decide⟩,⟨5405, by decide⟩,⟨5406, by decide⟩,⟨5407, by decide⟩,⟨5408, by decide⟩,⟨5409, by decide⟩,⟨5410, by decide⟩,⟨5411, by decide⟩,⟨5412, by decide⟩,⟨5413, by decide⟩,⟨5414, by decide⟩,⟨5415, by decide⟩,⟨5416, by decide⟩,⟨5417, by decide⟩,⟨5418, by decide⟩]
def part3 : List (Fin 77381) := [⟨5419, by decide⟩,⟨5420, by decide⟩,⟨5421, by decide⟩,⟨5422, by decide⟩,⟨5423, by decide⟩,⟨5424, by decide⟩,⟨5425, by decide⟩,⟨5426, by decide⟩,⟨5427, by decide⟩,⟨5428, by decide⟩,⟨5429, by decide⟩,⟨5430, by decide⟩,⟨5431, by decide⟩,⟨5432, by decide⟩,⟨5433, by decide⟩,⟨5434, by decide⟩]
def part4 : List (Fin 77381) := [⟨5435, by decide⟩,⟨5436, by decide⟩,⟨5437, by decide⟩,⟨5438, by decide⟩,⟨5439, by decide⟩,⟨5440, by decide⟩,⟨5441, by decide⟩,⟨5442, by decide⟩,⟨5443, by decide⟩,⟨5444, by decide⟩,⟨5445, by decide⟩,⟨5446, by decide⟩,⟨5447, by decide⟩,⟨5448, by decide⟩,⟨5449, by decide⟩,⟨5450, by decide⟩]
def part5 : List (Fin 77381) := [⟨5451, by decide⟩,⟨5452, by decide⟩,⟨5453, by decide⟩,⟨5454, by decide⟩,⟨5455, by decide⟩,⟨5456, by decide⟩,⟨5457, by decide⟩,⟨5458, by decide⟩,⟨5459, by decide⟩,⟨5460, by decide⟩,⟨5461, by decide⟩,⟨5462, by decide⟩,⟨5463, by decide⟩,⟨5464, by decide⟩,⟨5465, by decide⟩,⟨5466, by decide⟩]
def part6 : List (Fin 77381) := [⟨5467, by decide⟩,⟨5468, by decide⟩,⟨5469, by decide⟩,⟨5470, by decide⟩,⟨5471, by decide⟩,⟨5472, by decide⟩,⟨5473, by decide⟩,⟨5474, by decide⟩,⟨5475, by decide⟩,⟨5476, by decide⟩,⟨5477, by decide⟩,⟨5478, by decide⟩,⟨5479, by decide⟩,⟨5480, by decide⟩,⟨5481, by decide⟩,⟨5482, by decide⟩]
def part7 : List (Fin 77381) := [⟨5483, by decide⟩,⟨5484, by decide⟩,⟨5485, by decide⟩,⟨5486, by decide⟩,⟨5487, by decide⟩,⟨5488, by decide⟩,⟨5489, by decide⟩,⟨5490, by decide⟩,⟨5491, by decide⟩,⟨5492, by decide⟩,⟨5493, by decide⟩,⟨5494, by decide⟩,⟨5495, by decide⟩,⟨5496, by decide⟩,⟨5497, by decide⟩,⟨5498, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5371 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5371 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05371
