import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_62403`: IDs 62403 … 62530

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62403 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_62403
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62403, by decide⟩,⟨62404, by decide⟩,⟨62405, by decide⟩,⟨62406, by decide⟩,⟨62407, by decide⟩,⟨62408, by decide⟩,⟨62409, by decide⟩,⟨62410, by decide⟩,⟨62411, by decide⟩,⟨62412, by decide⟩,⟨62413, by decide⟩,⟨62414, by decide⟩,⟨62415, by decide⟩,⟨62416, by decide⟩,⟨62417, by decide⟩,⟨62418, by decide⟩]
def part1 : List (Fin 77381) := [⟨62419, by decide⟩,⟨62420, by decide⟩,⟨62421, by decide⟩,⟨62422, by decide⟩,⟨62423, by decide⟩,⟨62424, by decide⟩,⟨62425, by decide⟩,⟨62426, by decide⟩,⟨62427, by decide⟩,⟨62428, by decide⟩,⟨62429, by decide⟩,⟨62430, by decide⟩,⟨62431, by decide⟩,⟨62432, by decide⟩,⟨62433, by decide⟩,⟨62434, by decide⟩]
def part2 : List (Fin 77381) := [⟨62435, by decide⟩,⟨62436, by decide⟩,⟨62437, by decide⟩,⟨62438, by decide⟩,⟨62439, by decide⟩,⟨62440, by decide⟩,⟨62441, by decide⟩,⟨62442, by decide⟩,⟨62443, by decide⟩,⟨62444, by decide⟩,⟨62445, by decide⟩,⟨62446, by decide⟩,⟨62447, by decide⟩,⟨62448, by decide⟩,⟨62449, by decide⟩,⟨62450, by decide⟩]
def part3 : List (Fin 77381) := [⟨62451, by decide⟩,⟨62452, by decide⟩,⟨62453, by decide⟩,⟨62454, by decide⟩,⟨62455, by decide⟩,⟨62456, by decide⟩,⟨62457, by decide⟩,⟨62458, by decide⟩,⟨62459, by decide⟩,⟨62460, by decide⟩,⟨62461, by decide⟩,⟨62462, by decide⟩,⟨62463, by decide⟩,⟨62464, by decide⟩,⟨62465, by decide⟩,⟨62466, by decide⟩]
def part4 : List (Fin 77381) := [⟨62467, by decide⟩,⟨62468, by decide⟩,⟨62469, by decide⟩,⟨62470, by decide⟩,⟨62471, by decide⟩,⟨62472, by decide⟩,⟨62473, by decide⟩,⟨62474, by decide⟩,⟨62475, by decide⟩,⟨62476, by decide⟩,⟨62477, by decide⟩,⟨62478, by decide⟩,⟨62479, by decide⟩,⟨62480, by decide⟩,⟨62481, by decide⟩,⟨62482, by decide⟩]
def part5 : List (Fin 77381) := [⟨62483, by decide⟩,⟨62484, by decide⟩,⟨62485, by decide⟩,⟨62486, by decide⟩,⟨62487, by decide⟩,⟨62488, by decide⟩,⟨62489, by decide⟩,⟨62490, by decide⟩,⟨62491, by decide⟩,⟨62492, by decide⟩,⟨62493, by decide⟩,⟨62494, by decide⟩,⟨62495, by decide⟩,⟨62496, by decide⟩,⟨62497, by decide⟩,⟨62498, by decide⟩]
def part6 : List (Fin 77381) := [⟨62499, by decide⟩,⟨62500, by decide⟩,⟨62501, by decide⟩,⟨62502, by decide⟩,⟨62503, by decide⟩,⟨62504, by decide⟩,⟨62505, by decide⟩,⟨62506, by decide⟩,⟨62507, by decide⟩,⟨62508, by decide⟩,⟨62509, by decide⟩,⟨62510, by decide⟩,⟨62511, by decide⟩,⟨62512, by decide⟩,⟨62513, by decide⟩,⟨62514, by decide⟩]
def part7 : List (Fin 77381) := [⟨62515, by decide⟩,⟨62516, by decide⟩,⟨62517, by decide⟩,⟨62518, by decide⟩,⟨62519, by decide⟩,⟨62520, by decide⟩,⟨62521, by decide⟩,⟨62522, by decide⟩,⟨62523, by decide⟩,⟨62524, by decide⟩,⟨62525, by decide⟩,⟨62526, by decide⟩,⟨62527, by decide⟩,⟨62528, by decide⟩,⟨62529, by decide⟩,⟨62530, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62403 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62403 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_62403
