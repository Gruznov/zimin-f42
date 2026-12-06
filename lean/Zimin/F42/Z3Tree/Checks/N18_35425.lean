import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35425`: IDs 35425 … 35552

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35425 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35425
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35425, by decide⟩,⟨35426, by decide⟩,⟨35427, by decide⟩,⟨35428, by decide⟩,⟨35429, by decide⟩,⟨35430, by decide⟩,⟨35431, by decide⟩,⟨35432, by decide⟩,⟨35433, by decide⟩,⟨35434, by decide⟩,⟨35435, by decide⟩,⟨35436, by decide⟩,⟨35437, by decide⟩,⟨35438, by decide⟩,⟨35439, by decide⟩,⟨35440, by decide⟩]
def part1 : List (Fin 77381) := [⟨35441, by decide⟩,⟨35442, by decide⟩,⟨35443, by decide⟩,⟨35444, by decide⟩,⟨35445, by decide⟩,⟨35446, by decide⟩,⟨35447, by decide⟩,⟨35448, by decide⟩,⟨35449, by decide⟩,⟨35450, by decide⟩,⟨35451, by decide⟩,⟨35452, by decide⟩,⟨35453, by decide⟩,⟨35454, by decide⟩,⟨35455, by decide⟩,⟨35456, by decide⟩]
def part2 : List (Fin 77381) := [⟨35457, by decide⟩,⟨35458, by decide⟩,⟨35459, by decide⟩,⟨35460, by decide⟩,⟨35461, by decide⟩,⟨35462, by decide⟩,⟨35463, by decide⟩,⟨35464, by decide⟩,⟨35465, by decide⟩,⟨35466, by decide⟩,⟨35467, by decide⟩,⟨35468, by decide⟩,⟨35469, by decide⟩,⟨35470, by decide⟩,⟨35471, by decide⟩,⟨35472, by decide⟩]
def part3 : List (Fin 77381) := [⟨35473, by decide⟩,⟨35474, by decide⟩,⟨35475, by decide⟩,⟨35476, by decide⟩,⟨35477, by decide⟩,⟨35478, by decide⟩,⟨35479, by decide⟩,⟨35480, by decide⟩,⟨35481, by decide⟩,⟨35482, by decide⟩,⟨35483, by decide⟩,⟨35484, by decide⟩,⟨35485, by decide⟩,⟨35486, by decide⟩,⟨35487, by decide⟩,⟨35488, by decide⟩]
def part4 : List (Fin 77381) := [⟨35489, by decide⟩,⟨35490, by decide⟩,⟨35491, by decide⟩,⟨35492, by decide⟩,⟨35493, by decide⟩,⟨35494, by decide⟩,⟨35495, by decide⟩,⟨35496, by decide⟩,⟨35497, by decide⟩,⟨35498, by decide⟩,⟨35499, by decide⟩,⟨35500, by decide⟩,⟨35501, by decide⟩,⟨35502, by decide⟩,⟨35503, by decide⟩,⟨35504, by decide⟩]
def part5 : List (Fin 77381) := [⟨35505, by decide⟩,⟨35506, by decide⟩,⟨35507, by decide⟩,⟨35508, by decide⟩,⟨35509, by decide⟩,⟨35510, by decide⟩,⟨35511, by decide⟩,⟨35512, by decide⟩,⟨35513, by decide⟩,⟨35514, by decide⟩,⟨35515, by decide⟩,⟨35516, by decide⟩,⟨35517, by decide⟩,⟨35518, by decide⟩,⟨35519, by decide⟩,⟨35520, by decide⟩]
def part6 : List (Fin 77381) := [⟨35521, by decide⟩,⟨35522, by decide⟩,⟨35523, by decide⟩,⟨35524, by decide⟩,⟨35525, by decide⟩,⟨35526, by decide⟩,⟨35527, by decide⟩,⟨35528, by decide⟩,⟨35529, by decide⟩,⟨35530, by decide⟩,⟨35531, by decide⟩,⟨35532, by decide⟩,⟨35533, by decide⟩,⟨35534, by decide⟩,⟨35535, by decide⟩,⟨35536, by decide⟩]
def part7 : List (Fin 77381) := [⟨35537, by decide⟩,⟨35538, by decide⟩,⟨35539, by decide⟩,⟨35540, by decide⟩,⟨35541, by decide⟩,⟨35542, by decide⟩,⟨35543, by decide⟩,⟨35544, by decide⟩,⟨35545, by decide⟩,⟨35546, by decide⟩,⟨35547, by decide⟩,⟨35548, by decide⟩,⟨35549, by decide⟩,⟨35550, by decide⟩,⟨35551, by decide⟩,⟨35552, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35425 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35425 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35425
