import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23401`: IDs 23401 … 23528

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23401 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23401
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23401, by decide⟩,⟨23402, by decide⟩,⟨23403, by decide⟩,⟨23404, by decide⟩,⟨23405, by decide⟩,⟨23406, by decide⟩,⟨23407, by decide⟩,⟨23408, by decide⟩,⟨23409, by decide⟩,⟨23410, by decide⟩,⟨23411, by decide⟩,⟨23412, by decide⟩,⟨23413, by decide⟩,⟨23414, by decide⟩,⟨23415, by decide⟩,⟨23416, by decide⟩]
def part1 : List (Fin 77381) := [⟨23417, by decide⟩,⟨23418, by decide⟩,⟨23419, by decide⟩,⟨23420, by decide⟩,⟨23421, by decide⟩,⟨23422, by decide⟩,⟨23423, by decide⟩,⟨23424, by decide⟩,⟨23425, by decide⟩,⟨23426, by decide⟩,⟨23427, by decide⟩,⟨23428, by decide⟩,⟨23429, by decide⟩,⟨23430, by decide⟩,⟨23431, by decide⟩,⟨23432, by decide⟩]
def part2 : List (Fin 77381) := [⟨23433, by decide⟩,⟨23434, by decide⟩,⟨23435, by decide⟩,⟨23436, by decide⟩,⟨23437, by decide⟩,⟨23438, by decide⟩,⟨23439, by decide⟩,⟨23440, by decide⟩,⟨23441, by decide⟩,⟨23442, by decide⟩,⟨23443, by decide⟩,⟨23444, by decide⟩,⟨23445, by decide⟩,⟨23446, by decide⟩,⟨23447, by decide⟩,⟨23448, by decide⟩]
def part3 : List (Fin 77381) := [⟨23449, by decide⟩,⟨23450, by decide⟩,⟨23451, by decide⟩,⟨23452, by decide⟩,⟨23453, by decide⟩,⟨23454, by decide⟩,⟨23455, by decide⟩,⟨23456, by decide⟩,⟨23457, by decide⟩,⟨23458, by decide⟩,⟨23459, by decide⟩,⟨23460, by decide⟩,⟨23461, by decide⟩,⟨23462, by decide⟩,⟨23463, by decide⟩,⟨23464, by decide⟩]
def part4 : List (Fin 77381) := [⟨23465, by decide⟩,⟨23466, by decide⟩,⟨23467, by decide⟩,⟨23468, by decide⟩,⟨23469, by decide⟩,⟨23470, by decide⟩,⟨23471, by decide⟩,⟨23472, by decide⟩,⟨23473, by decide⟩,⟨23474, by decide⟩,⟨23475, by decide⟩,⟨23476, by decide⟩,⟨23477, by decide⟩,⟨23478, by decide⟩,⟨23479, by decide⟩,⟨23480, by decide⟩]
def part5 : List (Fin 77381) := [⟨23481, by decide⟩,⟨23482, by decide⟩,⟨23483, by decide⟩,⟨23484, by decide⟩,⟨23485, by decide⟩,⟨23486, by decide⟩,⟨23487, by decide⟩,⟨23488, by decide⟩,⟨23489, by decide⟩,⟨23490, by decide⟩,⟨23491, by decide⟩,⟨23492, by decide⟩,⟨23493, by decide⟩,⟨23494, by decide⟩,⟨23495, by decide⟩,⟨23496, by decide⟩]
def part6 : List (Fin 77381) := [⟨23497, by decide⟩,⟨23498, by decide⟩,⟨23499, by decide⟩,⟨23500, by decide⟩,⟨23501, by decide⟩,⟨23502, by decide⟩,⟨23503, by decide⟩,⟨23504, by decide⟩,⟨23505, by decide⟩,⟨23506, by decide⟩,⟨23507, by decide⟩,⟨23508, by decide⟩,⟨23509, by decide⟩,⟨23510, by decide⟩,⟨23511, by decide⟩,⟨23512, by decide⟩]
def part7 : List (Fin 77381) := [⟨23513, by decide⟩,⟨23514, by decide⟩,⟨23515, by decide⟩,⟨23516, by decide⟩,⟨23517, by decide⟩,⟨23518, by decide⟩,⟨23519, by decide⟩,⟨23520, by decide⟩,⟨23521, by decide⟩,⟨23522, by decide⟩,⟨23523, by decide⟩,⟨23524, by decide⟩,⟨23525, by decide⟩,⟨23526, by decide⟩,⟨23527, by decide⟩,⟨23528, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23401 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23401 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23401
