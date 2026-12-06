import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47571`: IDs 47571 … 47698

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47571 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47571
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47571, by decide⟩,⟨47572, by decide⟩,⟨47573, by decide⟩,⟨47574, by decide⟩,⟨47575, by decide⟩,⟨47576, by decide⟩,⟨47577, by decide⟩,⟨47578, by decide⟩,⟨47579, by decide⟩,⟨47580, by decide⟩,⟨47581, by decide⟩,⟨47582, by decide⟩,⟨47583, by decide⟩,⟨47584, by decide⟩,⟨47585, by decide⟩,⟨47586, by decide⟩]
def part1 : List (Fin 77381) := [⟨47587, by decide⟩,⟨47588, by decide⟩,⟨47589, by decide⟩,⟨47590, by decide⟩,⟨47591, by decide⟩,⟨47592, by decide⟩,⟨47593, by decide⟩,⟨47594, by decide⟩,⟨47595, by decide⟩,⟨47596, by decide⟩,⟨47597, by decide⟩,⟨47598, by decide⟩,⟨47599, by decide⟩,⟨47600, by decide⟩,⟨47601, by decide⟩,⟨47602, by decide⟩]
def part2 : List (Fin 77381) := [⟨47603, by decide⟩,⟨47604, by decide⟩,⟨47605, by decide⟩,⟨47606, by decide⟩,⟨47607, by decide⟩,⟨47608, by decide⟩,⟨47609, by decide⟩,⟨47610, by decide⟩,⟨47611, by decide⟩,⟨47612, by decide⟩,⟨47613, by decide⟩,⟨47614, by decide⟩,⟨47615, by decide⟩,⟨47616, by decide⟩,⟨47617, by decide⟩,⟨47618, by decide⟩]
def part3 : List (Fin 77381) := [⟨47619, by decide⟩,⟨47620, by decide⟩,⟨47621, by decide⟩,⟨47622, by decide⟩,⟨47623, by decide⟩,⟨47624, by decide⟩,⟨47625, by decide⟩,⟨47626, by decide⟩,⟨47627, by decide⟩,⟨47628, by decide⟩,⟨47629, by decide⟩,⟨47630, by decide⟩,⟨47631, by decide⟩,⟨47632, by decide⟩,⟨47633, by decide⟩,⟨47634, by decide⟩]
def part4 : List (Fin 77381) := [⟨47635, by decide⟩,⟨47636, by decide⟩,⟨47637, by decide⟩,⟨47638, by decide⟩,⟨47639, by decide⟩,⟨47640, by decide⟩,⟨47641, by decide⟩,⟨47642, by decide⟩,⟨47643, by decide⟩,⟨47644, by decide⟩,⟨47645, by decide⟩,⟨47646, by decide⟩,⟨47647, by decide⟩,⟨47648, by decide⟩,⟨47649, by decide⟩,⟨47650, by decide⟩]
def part5 : List (Fin 77381) := [⟨47651, by decide⟩,⟨47652, by decide⟩,⟨47653, by decide⟩,⟨47654, by decide⟩,⟨47655, by decide⟩,⟨47656, by decide⟩,⟨47657, by decide⟩,⟨47658, by decide⟩,⟨47659, by decide⟩,⟨47660, by decide⟩,⟨47661, by decide⟩,⟨47662, by decide⟩,⟨47663, by decide⟩,⟨47664, by decide⟩,⟨47665, by decide⟩,⟨47666, by decide⟩]
def part6 : List (Fin 77381) := [⟨47667, by decide⟩,⟨47668, by decide⟩,⟨47669, by decide⟩,⟨47670, by decide⟩,⟨47671, by decide⟩,⟨47672, by decide⟩,⟨47673, by decide⟩,⟨47674, by decide⟩,⟨47675, by decide⟩,⟨47676, by decide⟩,⟨47677, by decide⟩,⟨47678, by decide⟩,⟨47679, by decide⟩,⟨47680, by decide⟩,⟨47681, by decide⟩,⟨47682, by decide⟩]
def part7 : List (Fin 77381) := [⟨47683, by decide⟩,⟨47684, by decide⟩,⟨47685, by decide⟩,⟨47686, by decide⟩,⟨47687, by decide⟩,⟨47688, by decide⟩,⟨47689, by decide⟩,⟨47690, by decide⟩,⟨47691, by decide⟩,⟨47692, by decide⟩,⟨47693, by decide⟩,⟨47694, by decide⟩,⟨47695, by decide⟩,⟨47696, by decide⟩,⟨47697, by decide⟩,⟨47698, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47571 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47571 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47571
