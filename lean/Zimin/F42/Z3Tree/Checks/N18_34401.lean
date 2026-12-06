import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34401`: IDs 34401 … 34528

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34401 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34401
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34401, by decide⟩,⟨34402, by decide⟩,⟨34403, by decide⟩,⟨34404, by decide⟩,⟨34405, by decide⟩,⟨34406, by decide⟩,⟨34407, by decide⟩,⟨34408, by decide⟩,⟨34409, by decide⟩,⟨34410, by decide⟩,⟨34411, by decide⟩,⟨34412, by decide⟩,⟨34413, by decide⟩,⟨34414, by decide⟩,⟨34415, by decide⟩,⟨34416, by decide⟩]
def part1 : List (Fin 77381) := [⟨34417, by decide⟩,⟨34418, by decide⟩,⟨34419, by decide⟩,⟨34420, by decide⟩,⟨34421, by decide⟩,⟨34422, by decide⟩,⟨34423, by decide⟩,⟨34424, by decide⟩,⟨34425, by decide⟩,⟨34426, by decide⟩,⟨34427, by decide⟩,⟨34428, by decide⟩,⟨34429, by decide⟩,⟨34430, by decide⟩,⟨34431, by decide⟩,⟨34432, by decide⟩]
def part2 : List (Fin 77381) := [⟨34433, by decide⟩,⟨34434, by decide⟩,⟨34435, by decide⟩,⟨34436, by decide⟩,⟨34437, by decide⟩,⟨34438, by decide⟩,⟨34439, by decide⟩,⟨34440, by decide⟩,⟨34441, by decide⟩,⟨34442, by decide⟩,⟨34443, by decide⟩,⟨34444, by decide⟩,⟨34445, by decide⟩,⟨34446, by decide⟩,⟨34447, by decide⟩,⟨34448, by decide⟩]
def part3 : List (Fin 77381) := [⟨34449, by decide⟩,⟨34450, by decide⟩,⟨34451, by decide⟩,⟨34452, by decide⟩,⟨34453, by decide⟩,⟨34454, by decide⟩,⟨34455, by decide⟩,⟨34456, by decide⟩,⟨34457, by decide⟩,⟨34458, by decide⟩,⟨34459, by decide⟩,⟨34460, by decide⟩,⟨34461, by decide⟩,⟨34462, by decide⟩,⟨34463, by decide⟩,⟨34464, by decide⟩]
def part4 : List (Fin 77381) := [⟨34465, by decide⟩,⟨34466, by decide⟩,⟨34467, by decide⟩,⟨34468, by decide⟩,⟨34469, by decide⟩,⟨34470, by decide⟩,⟨34471, by decide⟩,⟨34472, by decide⟩,⟨34473, by decide⟩,⟨34474, by decide⟩,⟨34475, by decide⟩,⟨34476, by decide⟩,⟨34477, by decide⟩,⟨34478, by decide⟩,⟨34479, by decide⟩,⟨34480, by decide⟩]
def part5 : List (Fin 77381) := [⟨34481, by decide⟩,⟨34482, by decide⟩,⟨34483, by decide⟩,⟨34484, by decide⟩,⟨34485, by decide⟩,⟨34486, by decide⟩,⟨34487, by decide⟩,⟨34488, by decide⟩,⟨34489, by decide⟩,⟨34490, by decide⟩,⟨34491, by decide⟩,⟨34492, by decide⟩,⟨34493, by decide⟩,⟨34494, by decide⟩,⟨34495, by decide⟩,⟨34496, by decide⟩]
def part6 : List (Fin 77381) := [⟨34497, by decide⟩,⟨34498, by decide⟩,⟨34499, by decide⟩,⟨34500, by decide⟩,⟨34501, by decide⟩,⟨34502, by decide⟩,⟨34503, by decide⟩,⟨34504, by decide⟩,⟨34505, by decide⟩,⟨34506, by decide⟩,⟨34507, by decide⟩,⟨34508, by decide⟩,⟨34509, by decide⟩,⟨34510, by decide⟩,⟨34511, by decide⟩,⟨34512, by decide⟩]
def part7 : List (Fin 77381) := [⟨34513, by decide⟩,⟨34514, by decide⟩,⟨34515, by decide⟩,⟨34516, by decide⟩,⟨34517, by decide⟩,⟨34518, by decide⟩,⟨34519, by decide⟩,⟨34520, by decide⟩,⟨34521, by decide⟩,⟨34522, by decide⟩,⟨34523, by decide⟩,⟨34524, by decide⟩,⟨34525, by decide⟩,⟨34526, by decide⟩,⟨34527, by decide⟩,⟨34528, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34401 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34401 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34401
