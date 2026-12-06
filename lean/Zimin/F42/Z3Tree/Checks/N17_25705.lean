import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25705`: IDs 25705 … 25832

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25705 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25705
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25705, by decide⟩,⟨25706, by decide⟩,⟨25707, by decide⟩,⟨25708, by decide⟩,⟨25709, by decide⟩,⟨25710, by decide⟩,⟨25711, by decide⟩,⟨25712, by decide⟩,⟨25713, by decide⟩,⟨25714, by decide⟩,⟨25715, by decide⟩,⟨25716, by decide⟩,⟨25717, by decide⟩,⟨25718, by decide⟩,⟨25719, by decide⟩,⟨25720, by decide⟩]
def part1 : List (Fin 77381) := [⟨25721, by decide⟩,⟨25722, by decide⟩,⟨25723, by decide⟩,⟨25724, by decide⟩,⟨25725, by decide⟩,⟨25726, by decide⟩,⟨25727, by decide⟩,⟨25728, by decide⟩,⟨25729, by decide⟩,⟨25730, by decide⟩,⟨25731, by decide⟩,⟨25732, by decide⟩,⟨25733, by decide⟩,⟨25734, by decide⟩,⟨25735, by decide⟩,⟨25736, by decide⟩]
def part2 : List (Fin 77381) := [⟨25737, by decide⟩,⟨25738, by decide⟩,⟨25739, by decide⟩,⟨25740, by decide⟩,⟨25741, by decide⟩,⟨25742, by decide⟩,⟨25743, by decide⟩,⟨25744, by decide⟩,⟨25745, by decide⟩,⟨25746, by decide⟩,⟨25747, by decide⟩,⟨25748, by decide⟩,⟨25749, by decide⟩,⟨25750, by decide⟩,⟨25751, by decide⟩,⟨25752, by decide⟩]
def part3 : List (Fin 77381) := [⟨25753, by decide⟩,⟨25754, by decide⟩,⟨25755, by decide⟩,⟨25756, by decide⟩,⟨25757, by decide⟩,⟨25758, by decide⟩,⟨25759, by decide⟩,⟨25760, by decide⟩,⟨25761, by decide⟩,⟨25762, by decide⟩,⟨25763, by decide⟩,⟨25764, by decide⟩,⟨25765, by decide⟩,⟨25766, by decide⟩,⟨25767, by decide⟩,⟨25768, by decide⟩]
def part4 : List (Fin 77381) := [⟨25769, by decide⟩,⟨25770, by decide⟩,⟨25771, by decide⟩,⟨25772, by decide⟩,⟨25773, by decide⟩,⟨25774, by decide⟩,⟨25775, by decide⟩,⟨25776, by decide⟩,⟨25777, by decide⟩,⟨25778, by decide⟩,⟨25779, by decide⟩,⟨25780, by decide⟩,⟨25781, by decide⟩,⟨25782, by decide⟩,⟨25783, by decide⟩,⟨25784, by decide⟩]
def part5 : List (Fin 77381) := [⟨25785, by decide⟩,⟨25786, by decide⟩,⟨25787, by decide⟩,⟨25788, by decide⟩,⟨25789, by decide⟩,⟨25790, by decide⟩,⟨25791, by decide⟩,⟨25792, by decide⟩,⟨25793, by decide⟩,⟨25794, by decide⟩,⟨25795, by decide⟩,⟨25796, by decide⟩,⟨25797, by decide⟩,⟨25798, by decide⟩,⟨25799, by decide⟩,⟨25800, by decide⟩]
def part6 : List (Fin 77381) := [⟨25801, by decide⟩,⟨25802, by decide⟩,⟨25803, by decide⟩,⟨25804, by decide⟩,⟨25805, by decide⟩,⟨25806, by decide⟩,⟨25807, by decide⟩,⟨25808, by decide⟩,⟨25809, by decide⟩,⟨25810, by decide⟩,⟨25811, by decide⟩,⟨25812, by decide⟩,⟨25813, by decide⟩,⟨25814, by decide⟩,⟨25815, by decide⟩,⟨25816, by decide⟩]
def part7 : List (Fin 77381) := [⟨25817, by decide⟩,⟨25818, by decide⟩,⟨25819, by decide⟩,⟨25820, by decide⟩,⟨25821, by decide⟩,⟨25822, by decide⟩,⟨25823, by decide⟩,⟨25824, by decide⟩,⟨25825, by decide⟩,⟨25826, by decide⟩,⟨25827, by decide⟩,⟨25828, by decide⟩,⟨25829, by decide⟩,⟨25830, by decide⟩,⟨25831, by decide⟩,⟨25832, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25705 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25705 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25705
