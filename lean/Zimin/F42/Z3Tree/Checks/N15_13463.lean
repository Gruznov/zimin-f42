import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13463`: IDs 13463 … 13590

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13463 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13463
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13463, by decide⟩,⟨13464, by decide⟩,⟨13465, by decide⟩,⟨13466, by decide⟩,⟨13467, by decide⟩,⟨13468, by decide⟩,⟨13469, by decide⟩,⟨13470, by decide⟩,⟨13471, by decide⟩,⟨13472, by decide⟩,⟨13473, by decide⟩,⟨13474, by decide⟩,⟨13475, by decide⟩,⟨13476, by decide⟩,⟨13477, by decide⟩,⟨13478, by decide⟩]
def part1 : List (Fin 77381) := [⟨13479, by decide⟩,⟨13480, by decide⟩,⟨13481, by decide⟩,⟨13482, by decide⟩,⟨13483, by decide⟩,⟨13484, by decide⟩,⟨13485, by decide⟩,⟨13486, by decide⟩,⟨13487, by decide⟩,⟨13488, by decide⟩,⟨13489, by decide⟩,⟨13490, by decide⟩,⟨13491, by decide⟩,⟨13492, by decide⟩,⟨13493, by decide⟩,⟨13494, by decide⟩]
def part2 : List (Fin 77381) := [⟨13495, by decide⟩,⟨13496, by decide⟩,⟨13497, by decide⟩,⟨13498, by decide⟩,⟨13499, by decide⟩,⟨13500, by decide⟩,⟨13501, by decide⟩,⟨13502, by decide⟩,⟨13503, by decide⟩,⟨13504, by decide⟩,⟨13505, by decide⟩,⟨13506, by decide⟩,⟨13507, by decide⟩,⟨13508, by decide⟩,⟨13509, by decide⟩,⟨13510, by decide⟩]
def part3 : List (Fin 77381) := [⟨13511, by decide⟩,⟨13512, by decide⟩,⟨13513, by decide⟩,⟨13514, by decide⟩,⟨13515, by decide⟩,⟨13516, by decide⟩,⟨13517, by decide⟩,⟨13518, by decide⟩,⟨13519, by decide⟩,⟨13520, by decide⟩,⟨13521, by decide⟩,⟨13522, by decide⟩,⟨13523, by decide⟩,⟨13524, by decide⟩,⟨13525, by decide⟩,⟨13526, by decide⟩]
def part4 : List (Fin 77381) := [⟨13527, by decide⟩,⟨13528, by decide⟩,⟨13529, by decide⟩,⟨13530, by decide⟩,⟨13531, by decide⟩,⟨13532, by decide⟩,⟨13533, by decide⟩,⟨13534, by decide⟩,⟨13535, by decide⟩,⟨13536, by decide⟩,⟨13537, by decide⟩,⟨13538, by decide⟩,⟨13539, by decide⟩,⟨13540, by decide⟩,⟨13541, by decide⟩,⟨13542, by decide⟩]
def part5 : List (Fin 77381) := [⟨13543, by decide⟩,⟨13544, by decide⟩,⟨13545, by decide⟩,⟨13546, by decide⟩,⟨13547, by decide⟩,⟨13548, by decide⟩,⟨13549, by decide⟩,⟨13550, by decide⟩,⟨13551, by decide⟩,⟨13552, by decide⟩,⟨13553, by decide⟩,⟨13554, by decide⟩,⟨13555, by decide⟩,⟨13556, by decide⟩,⟨13557, by decide⟩,⟨13558, by decide⟩]
def part6 : List (Fin 77381) := [⟨13559, by decide⟩,⟨13560, by decide⟩,⟨13561, by decide⟩,⟨13562, by decide⟩,⟨13563, by decide⟩,⟨13564, by decide⟩,⟨13565, by decide⟩,⟨13566, by decide⟩,⟨13567, by decide⟩,⟨13568, by decide⟩,⟨13569, by decide⟩,⟨13570, by decide⟩,⟨13571, by decide⟩,⟨13572, by decide⟩,⟨13573, by decide⟩,⟨13574, by decide⟩]
def part7 : List (Fin 77381) := [⟨13575, by decide⟩,⟨13576, by decide⟩,⟨13577, by decide⟩,⟨13578, by decide⟩,⟨13579, by decide⟩,⟨13580, by decide⟩,⟨13581, by decide⟩,⟨13582, by decide⟩,⟨13583, by decide⟩,⟨13584, by decide⟩,⟨13585, by decide⟩,⟨13586, by decide⟩,⟨13587, by decide⟩,⟨13588, by decide⟩,⟨13589, by decide⟩,⟨13590, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13463 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13463 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13463
