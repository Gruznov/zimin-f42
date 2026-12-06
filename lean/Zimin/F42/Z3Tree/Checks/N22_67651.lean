import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67651`: IDs 67651 … 67778

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67651 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67651
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67651, by decide⟩,⟨67652, by decide⟩,⟨67653, by decide⟩,⟨67654, by decide⟩,⟨67655, by decide⟩,⟨67656, by decide⟩,⟨67657, by decide⟩,⟨67658, by decide⟩,⟨67659, by decide⟩,⟨67660, by decide⟩,⟨67661, by decide⟩,⟨67662, by decide⟩,⟨67663, by decide⟩,⟨67664, by decide⟩,⟨67665, by decide⟩,⟨67666, by decide⟩]
def part1 : List (Fin 77381) := [⟨67667, by decide⟩,⟨67668, by decide⟩,⟨67669, by decide⟩,⟨67670, by decide⟩,⟨67671, by decide⟩,⟨67672, by decide⟩,⟨67673, by decide⟩,⟨67674, by decide⟩,⟨67675, by decide⟩,⟨67676, by decide⟩,⟨67677, by decide⟩,⟨67678, by decide⟩,⟨67679, by decide⟩,⟨67680, by decide⟩,⟨67681, by decide⟩,⟨67682, by decide⟩]
def part2 : List (Fin 77381) := [⟨67683, by decide⟩,⟨67684, by decide⟩,⟨67685, by decide⟩,⟨67686, by decide⟩,⟨67687, by decide⟩,⟨67688, by decide⟩,⟨67689, by decide⟩,⟨67690, by decide⟩,⟨67691, by decide⟩,⟨67692, by decide⟩,⟨67693, by decide⟩,⟨67694, by decide⟩,⟨67695, by decide⟩,⟨67696, by decide⟩,⟨67697, by decide⟩,⟨67698, by decide⟩]
def part3 : List (Fin 77381) := [⟨67699, by decide⟩,⟨67700, by decide⟩,⟨67701, by decide⟩,⟨67702, by decide⟩,⟨67703, by decide⟩,⟨67704, by decide⟩,⟨67705, by decide⟩,⟨67706, by decide⟩,⟨67707, by decide⟩,⟨67708, by decide⟩,⟨67709, by decide⟩,⟨67710, by decide⟩,⟨67711, by decide⟩,⟨67712, by decide⟩,⟨67713, by decide⟩,⟨67714, by decide⟩]
def part4 : List (Fin 77381) := [⟨67715, by decide⟩,⟨67716, by decide⟩,⟨67717, by decide⟩,⟨67718, by decide⟩,⟨67719, by decide⟩,⟨67720, by decide⟩,⟨67721, by decide⟩,⟨67722, by decide⟩,⟨67723, by decide⟩,⟨67724, by decide⟩,⟨67725, by decide⟩,⟨67726, by decide⟩,⟨67727, by decide⟩,⟨67728, by decide⟩,⟨67729, by decide⟩,⟨67730, by decide⟩]
def part5 : List (Fin 77381) := [⟨67731, by decide⟩,⟨67732, by decide⟩,⟨67733, by decide⟩,⟨67734, by decide⟩,⟨67735, by decide⟩,⟨67736, by decide⟩,⟨67737, by decide⟩,⟨67738, by decide⟩,⟨67739, by decide⟩,⟨67740, by decide⟩,⟨67741, by decide⟩,⟨67742, by decide⟩,⟨67743, by decide⟩,⟨67744, by decide⟩,⟨67745, by decide⟩,⟨67746, by decide⟩]
def part6 : List (Fin 77381) := [⟨67747, by decide⟩,⟨67748, by decide⟩,⟨67749, by decide⟩,⟨67750, by decide⟩,⟨67751, by decide⟩,⟨67752, by decide⟩,⟨67753, by decide⟩,⟨67754, by decide⟩,⟨67755, by decide⟩,⟨67756, by decide⟩,⟨67757, by decide⟩,⟨67758, by decide⟩,⟨67759, by decide⟩,⟨67760, by decide⟩,⟨67761, by decide⟩,⟨67762, by decide⟩]
def part7 : List (Fin 77381) := [⟨67763, by decide⟩,⟨67764, by decide⟩,⟨67765, by decide⟩,⟨67766, by decide⟩,⟨67767, by decide⟩,⟨67768, by decide⟩,⟨67769, by decide⟩,⟨67770, by decide⟩,⟨67771, by decide⟩,⟨67772, by decide⟩,⟨67773, by decide⟩,⟨67774, by decide⟩,⟨67775, by decide⟩,⟨67776, by decide⟩,⟨67777, by decide⟩,⟨67778, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67651 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67651 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67651
