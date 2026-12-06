import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24425`: IDs 24425 … 24552

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24425 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24425
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24425, by decide⟩,⟨24426, by decide⟩,⟨24427, by decide⟩,⟨24428, by decide⟩,⟨24429, by decide⟩,⟨24430, by decide⟩,⟨24431, by decide⟩,⟨24432, by decide⟩,⟨24433, by decide⟩,⟨24434, by decide⟩,⟨24435, by decide⟩,⟨24436, by decide⟩,⟨24437, by decide⟩,⟨24438, by decide⟩,⟨24439, by decide⟩,⟨24440, by decide⟩]
def part1 : List (Fin 77381) := [⟨24441, by decide⟩,⟨24442, by decide⟩,⟨24443, by decide⟩,⟨24444, by decide⟩,⟨24445, by decide⟩,⟨24446, by decide⟩,⟨24447, by decide⟩,⟨24448, by decide⟩,⟨24449, by decide⟩,⟨24450, by decide⟩,⟨24451, by decide⟩,⟨24452, by decide⟩,⟨24453, by decide⟩,⟨24454, by decide⟩,⟨24455, by decide⟩,⟨24456, by decide⟩]
def part2 : List (Fin 77381) := [⟨24457, by decide⟩,⟨24458, by decide⟩,⟨24459, by decide⟩,⟨24460, by decide⟩,⟨24461, by decide⟩,⟨24462, by decide⟩,⟨24463, by decide⟩,⟨24464, by decide⟩,⟨24465, by decide⟩,⟨24466, by decide⟩,⟨24467, by decide⟩,⟨24468, by decide⟩,⟨24469, by decide⟩,⟨24470, by decide⟩,⟨24471, by decide⟩,⟨24472, by decide⟩]
def part3 : List (Fin 77381) := [⟨24473, by decide⟩,⟨24474, by decide⟩,⟨24475, by decide⟩,⟨24476, by decide⟩,⟨24477, by decide⟩,⟨24478, by decide⟩,⟨24479, by decide⟩,⟨24480, by decide⟩,⟨24481, by decide⟩,⟨24482, by decide⟩,⟨24483, by decide⟩,⟨24484, by decide⟩,⟨24485, by decide⟩,⟨24486, by decide⟩,⟨24487, by decide⟩,⟨24488, by decide⟩]
def part4 : List (Fin 77381) := [⟨24489, by decide⟩,⟨24490, by decide⟩,⟨24491, by decide⟩,⟨24492, by decide⟩,⟨24493, by decide⟩,⟨24494, by decide⟩,⟨24495, by decide⟩,⟨24496, by decide⟩,⟨24497, by decide⟩,⟨24498, by decide⟩,⟨24499, by decide⟩,⟨24500, by decide⟩,⟨24501, by decide⟩,⟨24502, by decide⟩,⟨24503, by decide⟩,⟨24504, by decide⟩]
def part5 : List (Fin 77381) := [⟨24505, by decide⟩,⟨24506, by decide⟩,⟨24507, by decide⟩,⟨24508, by decide⟩,⟨24509, by decide⟩,⟨24510, by decide⟩,⟨24511, by decide⟩,⟨24512, by decide⟩,⟨24513, by decide⟩,⟨24514, by decide⟩,⟨24515, by decide⟩,⟨24516, by decide⟩,⟨24517, by decide⟩,⟨24518, by decide⟩,⟨24519, by decide⟩,⟨24520, by decide⟩]
def part6 : List (Fin 77381) := [⟨24521, by decide⟩,⟨24522, by decide⟩,⟨24523, by decide⟩,⟨24524, by decide⟩,⟨24525, by decide⟩,⟨24526, by decide⟩,⟨24527, by decide⟩,⟨24528, by decide⟩,⟨24529, by decide⟩,⟨24530, by decide⟩,⟨24531, by decide⟩,⟨24532, by decide⟩,⟨24533, by decide⟩,⟨24534, by decide⟩,⟨24535, by decide⟩,⟨24536, by decide⟩]
def part7 : List (Fin 77381) := [⟨24537, by decide⟩,⟨24538, by decide⟩,⟨24539, by decide⟩,⟨24540, by decide⟩,⟨24541, by decide⟩,⟨24542, by decide⟩,⟨24543, by decide⟩,⟨24544, by decide⟩,⟨24545, by decide⟩,⟨24546, by decide⟩,⟨24547, by decide⟩,⟨24548, by decide⟩,⟨24549, by decide⟩,⟨24550, by decide⟩,⟨24551, by decide⟩,⟨24552, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24425 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24425 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24425
