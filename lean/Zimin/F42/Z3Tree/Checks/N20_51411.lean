import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51411`: IDs 51411 … 51538

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51411 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51411
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51411, by decide⟩,⟨51412, by decide⟩,⟨51413, by decide⟩,⟨51414, by decide⟩,⟨51415, by decide⟩,⟨51416, by decide⟩,⟨51417, by decide⟩,⟨51418, by decide⟩,⟨51419, by decide⟩,⟨51420, by decide⟩,⟨51421, by decide⟩,⟨51422, by decide⟩,⟨51423, by decide⟩,⟨51424, by decide⟩,⟨51425, by decide⟩,⟨51426, by decide⟩]
def part1 : List (Fin 77381) := [⟨51427, by decide⟩,⟨51428, by decide⟩,⟨51429, by decide⟩,⟨51430, by decide⟩,⟨51431, by decide⟩,⟨51432, by decide⟩,⟨51433, by decide⟩,⟨51434, by decide⟩,⟨51435, by decide⟩,⟨51436, by decide⟩,⟨51437, by decide⟩,⟨51438, by decide⟩,⟨51439, by decide⟩,⟨51440, by decide⟩,⟨51441, by decide⟩,⟨51442, by decide⟩]
def part2 : List (Fin 77381) := [⟨51443, by decide⟩,⟨51444, by decide⟩,⟨51445, by decide⟩,⟨51446, by decide⟩,⟨51447, by decide⟩,⟨51448, by decide⟩,⟨51449, by decide⟩,⟨51450, by decide⟩,⟨51451, by decide⟩,⟨51452, by decide⟩,⟨51453, by decide⟩,⟨51454, by decide⟩,⟨51455, by decide⟩,⟨51456, by decide⟩,⟨51457, by decide⟩,⟨51458, by decide⟩]
def part3 : List (Fin 77381) := [⟨51459, by decide⟩,⟨51460, by decide⟩,⟨51461, by decide⟩,⟨51462, by decide⟩,⟨51463, by decide⟩,⟨51464, by decide⟩,⟨51465, by decide⟩,⟨51466, by decide⟩,⟨51467, by decide⟩,⟨51468, by decide⟩,⟨51469, by decide⟩,⟨51470, by decide⟩,⟨51471, by decide⟩,⟨51472, by decide⟩,⟨51473, by decide⟩,⟨51474, by decide⟩]
def part4 : List (Fin 77381) := [⟨51475, by decide⟩,⟨51476, by decide⟩,⟨51477, by decide⟩,⟨51478, by decide⟩,⟨51479, by decide⟩,⟨51480, by decide⟩,⟨51481, by decide⟩,⟨51482, by decide⟩,⟨51483, by decide⟩,⟨51484, by decide⟩,⟨51485, by decide⟩,⟨51486, by decide⟩,⟨51487, by decide⟩,⟨51488, by decide⟩,⟨51489, by decide⟩,⟨51490, by decide⟩]
def part5 : List (Fin 77381) := [⟨51491, by decide⟩,⟨51492, by decide⟩,⟨51493, by decide⟩,⟨51494, by decide⟩,⟨51495, by decide⟩,⟨51496, by decide⟩,⟨51497, by decide⟩,⟨51498, by decide⟩,⟨51499, by decide⟩,⟨51500, by decide⟩,⟨51501, by decide⟩,⟨51502, by decide⟩,⟨51503, by decide⟩,⟨51504, by decide⟩,⟨51505, by decide⟩,⟨51506, by decide⟩]
def part6 : List (Fin 77381) := [⟨51507, by decide⟩,⟨51508, by decide⟩,⟨51509, by decide⟩,⟨51510, by decide⟩,⟨51511, by decide⟩,⟨51512, by decide⟩,⟨51513, by decide⟩,⟨51514, by decide⟩,⟨51515, by decide⟩,⟨51516, by decide⟩,⟨51517, by decide⟩,⟨51518, by decide⟩,⟨51519, by decide⟩,⟨51520, by decide⟩,⟨51521, by decide⟩,⟨51522, by decide⟩]
def part7 : List (Fin 77381) := [⟨51523, by decide⟩,⟨51524, by decide⟩,⟨51525, by decide⟩,⟨51526, by decide⟩,⟨51527, by decide⟩,⟨51528, by decide⟩,⟨51529, by decide⟩,⟨51530, by decide⟩,⟨51531, by decide⟩,⟨51532, by decide⟩,⟨51533, by decide⟩,⟨51534, by decide⟩,⟨51535, by decide⟩,⟨51536, by decide⟩,⟨51537, by decide⟩,⟨51538, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51411 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51411 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51411
