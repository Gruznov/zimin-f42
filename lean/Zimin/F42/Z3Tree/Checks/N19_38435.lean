import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38435`: IDs 38435 … 38562

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38435 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38435
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38435, by decide⟩,⟨38436, by decide⟩,⟨38437, by decide⟩,⟨38438, by decide⟩,⟨38439, by decide⟩,⟨38440, by decide⟩,⟨38441, by decide⟩,⟨38442, by decide⟩,⟨38443, by decide⟩,⟨38444, by decide⟩,⟨38445, by decide⟩,⟨38446, by decide⟩,⟨38447, by decide⟩,⟨38448, by decide⟩,⟨38449, by decide⟩,⟨38450, by decide⟩]
def part1 : List (Fin 77381) := [⟨38451, by decide⟩,⟨38452, by decide⟩,⟨38453, by decide⟩,⟨38454, by decide⟩,⟨38455, by decide⟩,⟨38456, by decide⟩,⟨38457, by decide⟩,⟨38458, by decide⟩,⟨38459, by decide⟩,⟨38460, by decide⟩,⟨38461, by decide⟩,⟨38462, by decide⟩,⟨38463, by decide⟩,⟨38464, by decide⟩,⟨38465, by decide⟩,⟨38466, by decide⟩]
def part2 : List (Fin 77381) := [⟨38467, by decide⟩,⟨38468, by decide⟩,⟨38469, by decide⟩,⟨38470, by decide⟩,⟨38471, by decide⟩,⟨38472, by decide⟩,⟨38473, by decide⟩,⟨38474, by decide⟩,⟨38475, by decide⟩,⟨38476, by decide⟩,⟨38477, by decide⟩,⟨38478, by decide⟩,⟨38479, by decide⟩,⟨38480, by decide⟩,⟨38481, by decide⟩,⟨38482, by decide⟩]
def part3 : List (Fin 77381) := [⟨38483, by decide⟩,⟨38484, by decide⟩,⟨38485, by decide⟩,⟨38486, by decide⟩,⟨38487, by decide⟩,⟨38488, by decide⟩,⟨38489, by decide⟩,⟨38490, by decide⟩,⟨38491, by decide⟩,⟨38492, by decide⟩,⟨38493, by decide⟩,⟨38494, by decide⟩,⟨38495, by decide⟩,⟨38496, by decide⟩,⟨38497, by decide⟩,⟨38498, by decide⟩]
def part4 : List (Fin 77381) := [⟨38499, by decide⟩,⟨38500, by decide⟩,⟨38501, by decide⟩,⟨38502, by decide⟩,⟨38503, by decide⟩,⟨38504, by decide⟩,⟨38505, by decide⟩,⟨38506, by decide⟩,⟨38507, by decide⟩,⟨38508, by decide⟩,⟨38509, by decide⟩,⟨38510, by decide⟩,⟨38511, by decide⟩,⟨38512, by decide⟩,⟨38513, by decide⟩,⟨38514, by decide⟩]
def part5 : List (Fin 77381) := [⟨38515, by decide⟩,⟨38516, by decide⟩,⟨38517, by decide⟩,⟨38518, by decide⟩,⟨38519, by decide⟩,⟨38520, by decide⟩,⟨38521, by decide⟩,⟨38522, by decide⟩,⟨38523, by decide⟩,⟨38524, by decide⟩,⟨38525, by decide⟩,⟨38526, by decide⟩,⟨38527, by decide⟩,⟨38528, by decide⟩,⟨38529, by decide⟩,⟨38530, by decide⟩]
def part6 : List (Fin 77381) := [⟨38531, by decide⟩,⟨38532, by decide⟩,⟨38533, by decide⟩,⟨38534, by decide⟩,⟨38535, by decide⟩,⟨38536, by decide⟩,⟨38537, by decide⟩,⟨38538, by decide⟩,⟨38539, by decide⟩,⟨38540, by decide⟩,⟨38541, by decide⟩,⟨38542, by decide⟩,⟨38543, by decide⟩,⟨38544, by decide⟩,⟨38545, by decide⟩,⟨38546, by decide⟩]
def part7 : List (Fin 77381) := [⟨38547, by decide⟩,⟨38548, by decide⟩,⟨38549, by decide⟩,⟨38550, by decide⟩,⟨38551, by decide⟩,⟨38552, by decide⟩,⟨38553, by decide⟩,⟨38554, by decide⟩,⟨38555, by decide⟩,⟨38556, by decide⟩,⟨38557, by decide⟩,⟨38558, by decide⟩,⟨38559, by decide⟩,⟨38560, by decide⟩,⟨38561, by decide⟩,⟨38562, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38435 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38435 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38435
