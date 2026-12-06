import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12439`: IDs 12439 … 12566

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12439 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12439
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12439, by decide⟩,⟨12440, by decide⟩,⟨12441, by decide⟩,⟨12442, by decide⟩,⟨12443, by decide⟩,⟨12444, by decide⟩,⟨12445, by decide⟩,⟨12446, by decide⟩,⟨12447, by decide⟩,⟨12448, by decide⟩,⟨12449, by decide⟩,⟨12450, by decide⟩,⟨12451, by decide⟩,⟨12452, by decide⟩,⟨12453, by decide⟩,⟨12454, by decide⟩]
def part1 : List (Fin 77381) := [⟨12455, by decide⟩,⟨12456, by decide⟩,⟨12457, by decide⟩,⟨12458, by decide⟩,⟨12459, by decide⟩,⟨12460, by decide⟩,⟨12461, by decide⟩,⟨12462, by decide⟩,⟨12463, by decide⟩,⟨12464, by decide⟩,⟨12465, by decide⟩,⟨12466, by decide⟩,⟨12467, by decide⟩,⟨12468, by decide⟩,⟨12469, by decide⟩,⟨12470, by decide⟩]
def part2 : List (Fin 77381) := [⟨12471, by decide⟩,⟨12472, by decide⟩,⟨12473, by decide⟩,⟨12474, by decide⟩,⟨12475, by decide⟩,⟨12476, by decide⟩,⟨12477, by decide⟩,⟨12478, by decide⟩,⟨12479, by decide⟩,⟨12480, by decide⟩,⟨12481, by decide⟩,⟨12482, by decide⟩,⟨12483, by decide⟩,⟨12484, by decide⟩,⟨12485, by decide⟩,⟨12486, by decide⟩]
def part3 : List (Fin 77381) := [⟨12487, by decide⟩,⟨12488, by decide⟩,⟨12489, by decide⟩,⟨12490, by decide⟩,⟨12491, by decide⟩,⟨12492, by decide⟩,⟨12493, by decide⟩,⟨12494, by decide⟩,⟨12495, by decide⟩,⟨12496, by decide⟩,⟨12497, by decide⟩,⟨12498, by decide⟩,⟨12499, by decide⟩,⟨12500, by decide⟩,⟨12501, by decide⟩,⟨12502, by decide⟩]
def part4 : List (Fin 77381) := [⟨12503, by decide⟩,⟨12504, by decide⟩,⟨12505, by decide⟩,⟨12506, by decide⟩,⟨12507, by decide⟩,⟨12508, by decide⟩,⟨12509, by decide⟩,⟨12510, by decide⟩,⟨12511, by decide⟩,⟨12512, by decide⟩,⟨12513, by decide⟩,⟨12514, by decide⟩,⟨12515, by decide⟩,⟨12516, by decide⟩,⟨12517, by decide⟩,⟨12518, by decide⟩]
def part5 : List (Fin 77381) := [⟨12519, by decide⟩,⟨12520, by decide⟩,⟨12521, by decide⟩,⟨12522, by decide⟩,⟨12523, by decide⟩,⟨12524, by decide⟩,⟨12525, by decide⟩,⟨12526, by decide⟩,⟨12527, by decide⟩,⟨12528, by decide⟩,⟨12529, by decide⟩,⟨12530, by decide⟩,⟨12531, by decide⟩,⟨12532, by decide⟩,⟨12533, by decide⟩,⟨12534, by decide⟩]
def part6 : List (Fin 77381) := [⟨12535, by decide⟩,⟨12536, by decide⟩,⟨12537, by decide⟩,⟨12538, by decide⟩,⟨12539, by decide⟩,⟨12540, by decide⟩,⟨12541, by decide⟩,⟨12542, by decide⟩,⟨12543, by decide⟩,⟨12544, by decide⟩,⟨12545, by decide⟩,⟨12546, by decide⟩,⟨12547, by decide⟩,⟨12548, by decide⟩,⟨12549, by decide⟩,⟨12550, by decide⟩]
def part7 : List (Fin 77381) := [⟨12551, by decide⟩,⟨12552, by decide⟩,⟨12553, by decide⟩,⟨12554, by decide⟩,⟨12555, by decide⟩,⟨12556, by decide⟩,⟨12557, by decide⟩,⟨12558, by decide⟩,⟨12559, by decide⟩,⟨12560, by decide⟩,⟨12561, by decide⟩,⟨12562, by decide⟩,⟨12563, by decide⟩,⟨12564, by decide⟩,⟨12565, by decide⟩,⟨12566, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12439 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12439 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12439
