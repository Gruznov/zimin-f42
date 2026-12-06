import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32353`: IDs 32353 … 32480

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32353 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32353
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32353, by decide⟩,⟨32354, by decide⟩,⟨32355, by decide⟩,⟨32356, by decide⟩,⟨32357, by decide⟩,⟨32358, by decide⟩,⟨32359, by decide⟩,⟨32360, by decide⟩,⟨32361, by decide⟩,⟨32362, by decide⟩,⟨32363, by decide⟩,⟨32364, by decide⟩,⟨32365, by decide⟩,⟨32366, by decide⟩,⟨32367, by decide⟩,⟨32368, by decide⟩]
def part1 : List (Fin 77381) := [⟨32369, by decide⟩,⟨32370, by decide⟩,⟨32371, by decide⟩,⟨32372, by decide⟩,⟨32373, by decide⟩,⟨32374, by decide⟩,⟨32375, by decide⟩,⟨32376, by decide⟩,⟨32377, by decide⟩,⟨32378, by decide⟩,⟨32379, by decide⟩,⟨32380, by decide⟩,⟨32381, by decide⟩,⟨32382, by decide⟩,⟨32383, by decide⟩,⟨32384, by decide⟩]
def part2 : List (Fin 77381) := [⟨32385, by decide⟩,⟨32386, by decide⟩,⟨32387, by decide⟩,⟨32388, by decide⟩,⟨32389, by decide⟩,⟨32390, by decide⟩,⟨32391, by decide⟩,⟨32392, by decide⟩,⟨32393, by decide⟩,⟨32394, by decide⟩,⟨32395, by decide⟩,⟨32396, by decide⟩,⟨32397, by decide⟩,⟨32398, by decide⟩,⟨32399, by decide⟩,⟨32400, by decide⟩]
def part3 : List (Fin 77381) := [⟨32401, by decide⟩,⟨32402, by decide⟩,⟨32403, by decide⟩,⟨32404, by decide⟩,⟨32405, by decide⟩,⟨32406, by decide⟩,⟨32407, by decide⟩,⟨32408, by decide⟩,⟨32409, by decide⟩,⟨32410, by decide⟩,⟨32411, by decide⟩,⟨32412, by decide⟩,⟨32413, by decide⟩,⟨32414, by decide⟩,⟨32415, by decide⟩,⟨32416, by decide⟩]
def part4 : List (Fin 77381) := [⟨32417, by decide⟩,⟨32418, by decide⟩,⟨32419, by decide⟩,⟨32420, by decide⟩,⟨32421, by decide⟩,⟨32422, by decide⟩,⟨32423, by decide⟩,⟨32424, by decide⟩,⟨32425, by decide⟩,⟨32426, by decide⟩,⟨32427, by decide⟩,⟨32428, by decide⟩,⟨32429, by decide⟩,⟨32430, by decide⟩,⟨32431, by decide⟩,⟨32432, by decide⟩]
def part5 : List (Fin 77381) := [⟨32433, by decide⟩,⟨32434, by decide⟩,⟨32435, by decide⟩,⟨32436, by decide⟩,⟨32437, by decide⟩,⟨32438, by decide⟩,⟨32439, by decide⟩,⟨32440, by decide⟩,⟨32441, by decide⟩,⟨32442, by decide⟩,⟨32443, by decide⟩,⟨32444, by decide⟩,⟨32445, by decide⟩,⟨32446, by decide⟩,⟨32447, by decide⟩,⟨32448, by decide⟩]
def part6 : List (Fin 77381) := [⟨32449, by decide⟩,⟨32450, by decide⟩,⟨32451, by decide⟩,⟨32452, by decide⟩,⟨32453, by decide⟩,⟨32454, by decide⟩,⟨32455, by decide⟩,⟨32456, by decide⟩,⟨32457, by decide⟩,⟨32458, by decide⟩,⟨32459, by decide⟩,⟨32460, by decide⟩,⟨32461, by decide⟩,⟨32462, by decide⟩,⟨32463, by decide⟩,⟨32464, by decide⟩]
def part7 : List (Fin 77381) := [⟨32465, by decide⟩,⟨32466, by decide⟩,⟨32467, by decide⟩,⟨32468, by decide⟩,⟨32469, by decide⟩,⟨32470, by decide⟩,⟨32471, by decide⟩,⟨32472, by decide⟩,⟨32473, by decide⟩,⟨32474, by decide⟩,⟨32475, by decide⟩,⟨32476, by decide⟩,⟨32477, by decide⟩,⟨32478, by decide⟩,⟨32479, by decide⟩,⟨32480, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32353 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32353 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32353
