import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40739`: IDs 40739 … 40866

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40739 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40739
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40739, by decide⟩,⟨40740, by decide⟩,⟨40741, by decide⟩,⟨40742, by decide⟩,⟨40743, by decide⟩,⟨40744, by decide⟩,⟨40745, by decide⟩,⟨40746, by decide⟩,⟨40747, by decide⟩,⟨40748, by decide⟩,⟨40749, by decide⟩,⟨40750, by decide⟩,⟨40751, by decide⟩,⟨40752, by decide⟩,⟨40753, by decide⟩,⟨40754, by decide⟩]
def part1 : List (Fin 77381) := [⟨40755, by decide⟩,⟨40756, by decide⟩,⟨40757, by decide⟩,⟨40758, by decide⟩,⟨40759, by decide⟩,⟨40760, by decide⟩,⟨40761, by decide⟩,⟨40762, by decide⟩,⟨40763, by decide⟩,⟨40764, by decide⟩,⟨40765, by decide⟩,⟨40766, by decide⟩,⟨40767, by decide⟩,⟨40768, by decide⟩,⟨40769, by decide⟩,⟨40770, by decide⟩]
def part2 : List (Fin 77381) := [⟨40771, by decide⟩,⟨40772, by decide⟩,⟨40773, by decide⟩,⟨40774, by decide⟩,⟨40775, by decide⟩,⟨40776, by decide⟩,⟨40777, by decide⟩,⟨40778, by decide⟩,⟨40779, by decide⟩,⟨40780, by decide⟩,⟨40781, by decide⟩,⟨40782, by decide⟩,⟨40783, by decide⟩,⟨40784, by decide⟩,⟨40785, by decide⟩,⟨40786, by decide⟩]
def part3 : List (Fin 77381) := [⟨40787, by decide⟩,⟨40788, by decide⟩,⟨40789, by decide⟩,⟨40790, by decide⟩,⟨40791, by decide⟩,⟨40792, by decide⟩,⟨40793, by decide⟩,⟨40794, by decide⟩,⟨40795, by decide⟩,⟨40796, by decide⟩,⟨40797, by decide⟩,⟨40798, by decide⟩,⟨40799, by decide⟩,⟨40800, by decide⟩,⟨40801, by decide⟩,⟨40802, by decide⟩]
def part4 : List (Fin 77381) := [⟨40803, by decide⟩,⟨40804, by decide⟩,⟨40805, by decide⟩,⟨40806, by decide⟩,⟨40807, by decide⟩,⟨40808, by decide⟩,⟨40809, by decide⟩,⟨40810, by decide⟩,⟨40811, by decide⟩,⟨40812, by decide⟩,⟨40813, by decide⟩,⟨40814, by decide⟩,⟨40815, by decide⟩,⟨40816, by decide⟩,⟨40817, by decide⟩,⟨40818, by decide⟩]
def part5 : List (Fin 77381) := [⟨40819, by decide⟩,⟨40820, by decide⟩,⟨40821, by decide⟩,⟨40822, by decide⟩,⟨40823, by decide⟩,⟨40824, by decide⟩,⟨40825, by decide⟩,⟨40826, by decide⟩,⟨40827, by decide⟩,⟨40828, by decide⟩,⟨40829, by decide⟩,⟨40830, by decide⟩,⟨40831, by decide⟩,⟨40832, by decide⟩,⟨40833, by decide⟩,⟨40834, by decide⟩]
def part6 : List (Fin 77381) := [⟨40835, by decide⟩,⟨40836, by decide⟩,⟨40837, by decide⟩,⟨40838, by decide⟩,⟨40839, by decide⟩,⟨40840, by decide⟩,⟨40841, by decide⟩,⟨40842, by decide⟩,⟨40843, by decide⟩,⟨40844, by decide⟩,⟨40845, by decide⟩,⟨40846, by decide⟩,⟨40847, by decide⟩,⟨40848, by decide⟩,⟨40849, by decide⟩,⟨40850, by decide⟩]
def part7 : List (Fin 77381) := [⟨40851, by decide⟩,⟨40852, by decide⟩,⟨40853, by decide⟩,⟨40854, by decide⟩,⟨40855, by decide⟩,⟨40856, by decide⟩,⟨40857, by decide⟩,⟨40858, by decide⟩,⟨40859, by decide⟩,⟨40860, by decide⟩,⟨40861, by decide⟩,⟨40862, by decide⟩,⟨40863, by decide⟩,⟨40864, by decide⟩,⟨40865, by decide⟩,⟨40866, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40739 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40739 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40739
