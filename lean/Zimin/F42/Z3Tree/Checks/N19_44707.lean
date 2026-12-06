import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44707`: IDs 44707 … 44834

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44707 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44707
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44707, by decide⟩,⟨44708, by decide⟩,⟨44709, by decide⟩,⟨44710, by decide⟩,⟨44711, by decide⟩,⟨44712, by decide⟩,⟨44713, by decide⟩,⟨44714, by decide⟩,⟨44715, by decide⟩,⟨44716, by decide⟩,⟨44717, by decide⟩,⟨44718, by decide⟩,⟨44719, by decide⟩,⟨44720, by decide⟩,⟨44721, by decide⟩,⟨44722, by decide⟩]
def part1 : List (Fin 77381) := [⟨44723, by decide⟩,⟨44724, by decide⟩,⟨44725, by decide⟩,⟨44726, by decide⟩,⟨44727, by decide⟩,⟨44728, by decide⟩,⟨44729, by decide⟩,⟨44730, by decide⟩,⟨44731, by decide⟩,⟨44732, by decide⟩,⟨44733, by decide⟩,⟨44734, by decide⟩,⟨44735, by decide⟩,⟨44736, by decide⟩,⟨44737, by decide⟩,⟨44738, by decide⟩]
def part2 : List (Fin 77381) := [⟨44739, by decide⟩,⟨44740, by decide⟩,⟨44741, by decide⟩,⟨44742, by decide⟩,⟨44743, by decide⟩,⟨44744, by decide⟩,⟨44745, by decide⟩,⟨44746, by decide⟩,⟨44747, by decide⟩,⟨44748, by decide⟩,⟨44749, by decide⟩,⟨44750, by decide⟩,⟨44751, by decide⟩,⟨44752, by decide⟩,⟨44753, by decide⟩,⟨44754, by decide⟩]
def part3 : List (Fin 77381) := [⟨44755, by decide⟩,⟨44756, by decide⟩,⟨44757, by decide⟩,⟨44758, by decide⟩,⟨44759, by decide⟩,⟨44760, by decide⟩,⟨44761, by decide⟩,⟨44762, by decide⟩,⟨44763, by decide⟩,⟨44764, by decide⟩,⟨44765, by decide⟩,⟨44766, by decide⟩,⟨44767, by decide⟩,⟨44768, by decide⟩,⟨44769, by decide⟩,⟨44770, by decide⟩]
def part4 : List (Fin 77381) := [⟨44771, by decide⟩,⟨44772, by decide⟩,⟨44773, by decide⟩,⟨44774, by decide⟩,⟨44775, by decide⟩,⟨44776, by decide⟩,⟨44777, by decide⟩,⟨44778, by decide⟩,⟨44779, by decide⟩,⟨44780, by decide⟩,⟨44781, by decide⟩,⟨44782, by decide⟩,⟨44783, by decide⟩,⟨44784, by decide⟩,⟨44785, by decide⟩,⟨44786, by decide⟩]
def part5 : List (Fin 77381) := [⟨44787, by decide⟩,⟨44788, by decide⟩,⟨44789, by decide⟩,⟨44790, by decide⟩,⟨44791, by decide⟩,⟨44792, by decide⟩,⟨44793, by decide⟩,⟨44794, by decide⟩,⟨44795, by decide⟩,⟨44796, by decide⟩,⟨44797, by decide⟩,⟨44798, by decide⟩,⟨44799, by decide⟩,⟨44800, by decide⟩,⟨44801, by decide⟩,⟨44802, by decide⟩]
def part6 : List (Fin 77381) := [⟨44803, by decide⟩,⟨44804, by decide⟩,⟨44805, by decide⟩,⟨44806, by decide⟩,⟨44807, by decide⟩,⟨44808, by decide⟩,⟨44809, by decide⟩,⟨44810, by decide⟩,⟨44811, by decide⟩,⟨44812, by decide⟩,⟨44813, by decide⟩,⟨44814, by decide⟩,⟨44815, by decide⟩,⟨44816, by decide⟩,⟨44817, by decide⟩,⟨44818, by decide⟩]
def part7 : List (Fin 77381) := [⟨44819, by decide⟩,⟨44820, by decide⟩,⟨44821, by decide⟩,⟨44822, by decide⟩,⟨44823, by decide⟩,⟨44824, by decide⟩,⟨44825, by decide⟩,⟨44826, by decide⟩,⟨44827, by decide⟩,⟨44828, by decide⟩,⟨44829, by decide⟩,⟨44830, by decide⟩,⟨44831, by decide⟩,⟨44832, by decide⟩,⟨44833, by decide⟩,⟨44834, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44707 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44707 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44707
