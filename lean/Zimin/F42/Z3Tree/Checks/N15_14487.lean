import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14487`: IDs 14487 … 14614

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14487 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14487
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14487, by decide⟩,⟨14488, by decide⟩,⟨14489, by decide⟩,⟨14490, by decide⟩,⟨14491, by decide⟩,⟨14492, by decide⟩,⟨14493, by decide⟩,⟨14494, by decide⟩,⟨14495, by decide⟩,⟨14496, by decide⟩,⟨14497, by decide⟩,⟨14498, by decide⟩,⟨14499, by decide⟩,⟨14500, by decide⟩,⟨14501, by decide⟩,⟨14502, by decide⟩]
def part1 : List (Fin 77381) := [⟨14503, by decide⟩,⟨14504, by decide⟩,⟨14505, by decide⟩,⟨14506, by decide⟩,⟨14507, by decide⟩,⟨14508, by decide⟩,⟨14509, by decide⟩,⟨14510, by decide⟩,⟨14511, by decide⟩,⟨14512, by decide⟩,⟨14513, by decide⟩,⟨14514, by decide⟩,⟨14515, by decide⟩,⟨14516, by decide⟩,⟨14517, by decide⟩,⟨14518, by decide⟩]
def part2 : List (Fin 77381) := [⟨14519, by decide⟩,⟨14520, by decide⟩,⟨14521, by decide⟩,⟨14522, by decide⟩,⟨14523, by decide⟩,⟨14524, by decide⟩,⟨14525, by decide⟩,⟨14526, by decide⟩,⟨14527, by decide⟩,⟨14528, by decide⟩,⟨14529, by decide⟩,⟨14530, by decide⟩,⟨14531, by decide⟩,⟨14532, by decide⟩,⟨14533, by decide⟩,⟨14534, by decide⟩]
def part3 : List (Fin 77381) := [⟨14535, by decide⟩,⟨14536, by decide⟩,⟨14537, by decide⟩,⟨14538, by decide⟩,⟨14539, by decide⟩,⟨14540, by decide⟩,⟨14541, by decide⟩,⟨14542, by decide⟩,⟨14543, by decide⟩,⟨14544, by decide⟩,⟨14545, by decide⟩,⟨14546, by decide⟩,⟨14547, by decide⟩,⟨14548, by decide⟩,⟨14549, by decide⟩,⟨14550, by decide⟩]
def part4 : List (Fin 77381) := [⟨14551, by decide⟩,⟨14552, by decide⟩,⟨14553, by decide⟩,⟨14554, by decide⟩,⟨14555, by decide⟩,⟨14556, by decide⟩,⟨14557, by decide⟩,⟨14558, by decide⟩,⟨14559, by decide⟩,⟨14560, by decide⟩,⟨14561, by decide⟩,⟨14562, by decide⟩,⟨14563, by decide⟩,⟨14564, by decide⟩,⟨14565, by decide⟩,⟨14566, by decide⟩]
def part5 : List (Fin 77381) := [⟨14567, by decide⟩,⟨14568, by decide⟩,⟨14569, by decide⟩,⟨14570, by decide⟩,⟨14571, by decide⟩,⟨14572, by decide⟩,⟨14573, by decide⟩,⟨14574, by decide⟩,⟨14575, by decide⟩,⟨14576, by decide⟩,⟨14577, by decide⟩,⟨14578, by decide⟩,⟨14579, by decide⟩,⟨14580, by decide⟩,⟨14581, by decide⟩,⟨14582, by decide⟩]
def part6 : List (Fin 77381) := [⟨14583, by decide⟩,⟨14584, by decide⟩,⟨14585, by decide⟩,⟨14586, by decide⟩,⟨14587, by decide⟩,⟨14588, by decide⟩,⟨14589, by decide⟩,⟨14590, by decide⟩,⟨14591, by decide⟩,⟨14592, by decide⟩,⟨14593, by decide⟩,⟨14594, by decide⟩,⟨14595, by decide⟩,⟨14596, by decide⟩,⟨14597, by decide⟩,⟨14598, by decide⟩]
def part7 : List (Fin 77381) := [⟨14599, by decide⟩,⟨14600, by decide⟩,⟨14601, by decide⟩,⟨14602, by decide⟩,⟨14603, by decide⟩,⟨14604, by decide⟩,⟨14605, by decide⟩,⟨14606, by decide⟩,⟨14607, by decide⟩,⟨14608, by decide⟩,⟨14609, by decide⟩,⟨14610, by decide⟩,⟨14611, by decide⟩,⟨14612, by decide⟩,⟨14613, by decide⟩,⟨14614, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14487 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14487 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14487
