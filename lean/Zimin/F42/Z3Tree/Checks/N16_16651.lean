import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16651`: IDs 16651 … 16778

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16651 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16651
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16651, by decide⟩,⟨16652, by decide⟩,⟨16653, by decide⟩,⟨16654, by decide⟩,⟨16655, by decide⟩,⟨16656, by decide⟩,⟨16657, by decide⟩,⟨16658, by decide⟩,⟨16659, by decide⟩,⟨16660, by decide⟩,⟨16661, by decide⟩,⟨16662, by decide⟩,⟨16663, by decide⟩,⟨16664, by decide⟩,⟨16665, by decide⟩,⟨16666, by decide⟩]
def part1 : List (Fin 77381) := [⟨16667, by decide⟩,⟨16668, by decide⟩,⟨16669, by decide⟩,⟨16670, by decide⟩,⟨16671, by decide⟩,⟨16672, by decide⟩,⟨16673, by decide⟩,⟨16674, by decide⟩,⟨16675, by decide⟩,⟨16676, by decide⟩,⟨16677, by decide⟩,⟨16678, by decide⟩,⟨16679, by decide⟩,⟨16680, by decide⟩,⟨16681, by decide⟩,⟨16682, by decide⟩]
def part2 : List (Fin 77381) := [⟨16683, by decide⟩,⟨16684, by decide⟩,⟨16685, by decide⟩,⟨16686, by decide⟩,⟨16687, by decide⟩,⟨16688, by decide⟩,⟨16689, by decide⟩,⟨16690, by decide⟩,⟨16691, by decide⟩,⟨16692, by decide⟩,⟨16693, by decide⟩,⟨16694, by decide⟩,⟨16695, by decide⟩,⟨16696, by decide⟩,⟨16697, by decide⟩,⟨16698, by decide⟩]
def part3 : List (Fin 77381) := [⟨16699, by decide⟩,⟨16700, by decide⟩,⟨16701, by decide⟩,⟨16702, by decide⟩,⟨16703, by decide⟩,⟨16704, by decide⟩,⟨16705, by decide⟩,⟨16706, by decide⟩,⟨16707, by decide⟩,⟨16708, by decide⟩,⟨16709, by decide⟩,⟨16710, by decide⟩,⟨16711, by decide⟩,⟨16712, by decide⟩,⟨16713, by decide⟩,⟨16714, by decide⟩]
def part4 : List (Fin 77381) := [⟨16715, by decide⟩,⟨16716, by decide⟩,⟨16717, by decide⟩,⟨16718, by decide⟩,⟨16719, by decide⟩,⟨16720, by decide⟩,⟨16721, by decide⟩,⟨16722, by decide⟩,⟨16723, by decide⟩,⟨16724, by decide⟩,⟨16725, by decide⟩,⟨16726, by decide⟩,⟨16727, by decide⟩,⟨16728, by decide⟩,⟨16729, by decide⟩,⟨16730, by decide⟩]
def part5 : List (Fin 77381) := [⟨16731, by decide⟩,⟨16732, by decide⟩,⟨16733, by decide⟩,⟨16734, by decide⟩,⟨16735, by decide⟩,⟨16736, by decide⟩,⟨16737, by decide⟩,⟨16738, by decide⟩,⟨16739, by decide⟩,⟨16740, by decide⟩,⟨16741, by decide⟩,⟨16742, by decide⟩,⟨16743, by decide⟩,⟨16744, by decide⟩,⟨16745, by decide⟩,⟨16746, by decide⟩]
def part6 : List (Fin 77381) := [⟨16747, by decide⟩,⟨16748, by decide⟩,⟨16749, by decide⟩,⟨16750, by decide⟩,⟨16751, by decide⟩,⟨16752, by decide⟩,⟨16753, by decide⟩,⟨16754, by decide⟩,⟨16755, by decide⟩,⟨16756, by decide⟩,⟨16757, by decide⟩,⟨16758, by decide⟩,⟨16759, by decide⟩,⟨16760, by decide⟩,⟨16761, by decide⟩,⟨16762, by decide⟩]
def part7 : List (Fin 77381) := [⟨16763, by decide⟩,⟨16764, by decide⟩,⟨16765, by decide⟩,⟨16766, by decide⟩,⟨16767, by decide⟩,⟨16768, by decide⟩,⟨16769, by decide⟩,⟨16770, by decide⟩,⟨16771, by decide⟩,⟨16772, by decide⟩,⟨16773, by decide⟩,⟨16774, by decide⟩,⟨16775, by decide⟩,⟨16776, by decide⟩,⟨16777, by decide⟩,⟨16778, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16651 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16651 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16651
