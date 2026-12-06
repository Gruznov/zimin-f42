import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56475`: IDs 56475 … 56602

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56475 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56475
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56475, by decide⟩,⟨56476, by decide⟩,⟨56477, by decide⟩,⟨56478, by decide⟩,⟨56479, by decide⟩,⟨56480, by decide⟩,⟨56481, by decide⟩,⟨56482, by decide⟩,⟨56483, by decide⟩,⟨56484, by decide⟩,⟨56485, by decide⟩,⟨56486, by decide⟩,⟨56487, by decide⟩,⟨56488, by decide⟩,⟨56489, by decide⟩,⟨56490, by decide⟩]
def part1 : List (Fin 77381) := [⟨56491, by decide⟩,⟨56492, by decide⟩,⟨56493, by decide⟩,⟨56494, by decide⟩,⟨56495, by decide⟩,⟨56496, by decide⟩,⟨56497, by decide⟩,⟨56498, by decide⟩,⟨56499, by decide⟩,⟨56500, by decide⟩,⟨56501, by decide⟩,⟨56502, by decide⟩,⟨56503, by decide⟩,⟨56504, by decide⟩,⟨56505, by decide⟩,⟨56506, by decide⟩]
def part2 : List (Fin 77381) := [⟨56507, by decide⟩,⟨56508, by decide⟩,⟨56509, by decide⟩,⟨56510, by decide⟩,⟨56511, by decide⟩,⟨56512, by decide⟩,⟨56513, by decide⟩,⟨56514, by decide⟩,⟨56515, by decide⟩,⟨56516, by decide⟩,⟨56517, by decide⟩,⟨56518, by decide⟩,⟨56519, by decide⟩,⟨56520, by decide⟩,⟨56521, by decide⟩,⟨56522, by decide⟩]
def part3 : List (Fin 77381) := [⟨56523, by decide⟩,⟨56524, by decide⟩,⟨56525, by decide⟩,⟨56526, by decide⟩,⟨56527, by decide⟩,⟨56528, by decide⟩,⟨56529, by decide⟩,⟨56530, by decide⟩,⟨56531, by decide⟩,⟨56532, by decide⟩,⟨56533, by decide⟩,⟨56534, by decide⟩,⟨56535, by decide⟩,⟨56536, by decide⟩,⟨56537, by decide⟩,⟨56538, by decide⟩]
def part4 : List (Fin 77381) := [⟨56539, by decide⟩,⟨56540, by decide⟩,⟨56541, by decide⟩,⟨56542, by decide⟩,⟨56543, by decide⟩,⟨56544, by decide⟩,⟨56545, by decide⟩,⟨56546, by decide⟩,⟨56547, by decide⟩,⟨56548, by decide⟩,⟨56549, by decide⟩,⟨56550, by decide⟩,⟨56551, by decide⟩,⟨56552, by decide⟩,⟨56553, by decide⟩,⟨56554, by decide⟩]
def part5 : List (Fin 77381) := [⟨56555, by decide⟩,⟨56556, by decide⟩,⟨56557, by decide⟩,⟨56558, by decide⟩,⟨56559, by decide⟩,⟨56560, by decide⟩,⟨56561, by decide⟩,⟨56562, by decide⟩,⟨56563, by decide⟩,⟨56564, by decide⟩,⟨56565, by decide⟩,⟨56566, by decide⟩,⟨56567, by decide⟩,⟨56568, by decide⟩,⟨56569, by decide⟩,⟨56570, by decide⟩]
def part6 : List (Fin 77381) := [⟨56571, by decide⟩,⟨56572, by decide⟩,⟨56573, by decide⟩,⟨56574, by decide⟩,⟨56575, by decide⟩,⟨56576, by decide⟩,⟨56577, by decide⟩,⟨56578, by decide⟩,⟨56579, by decide⟩,⟨56580, by decide⟩,⟨56581, by decide⟩,⟨56582, by decide⟩,⟨56583, by decide⟩,⟨56584, by decide⟩,⟨56585, by decide⟩,⟨56586, by decide⟩]
def part7 : List (Fin 77381) := [⟨56587, by decide⟩,⟨56588, by decide⟩,⟨56589, by decide⟩,⟨56590, by decide⟩,⟨56591, by decide⟩,⟨56592, by decide⟩,⟨56593, by decide⟩,⟨56594, by decide⟩,⟨56595, by decide⟩,⟨56596, by decide⟩,⟨56597, by decide⟩,⟨56598, by decide⟩,⟨56599, by decide⟩,⟨56600, by decide⟩,⟨56601, by decide⟩,⟨56602, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56475 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56475 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56475
