import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41763`: IDs 41763 … 41890

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41763 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41763
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41763, by decide⟩,⟨41764, by decide⟩,⟨41765, by decide⟩,⟨41766, by decide⟩,⟨41767, by decide⟩,⟨41768, by decide⟩,⟨41769, by decide⟩,⟨41770, by decide⟩,⟨41771, by decide⟩,⟨41772, by decide⟩,⟨41773, by decide⟩,⟨41774, by decide⟩,⟨41775, by decide⟩,⟨41776, by decide⟩,⟨41777, by decide⟩,⟨41778, by decide⟩]
def part1 : List (Fin 77381) := [⟨41779, by decide⟩,⟨41780, by decide⟩,⟨41781, by decide⟩,⟨41782, by decide⟩,⟨41783, by decide⟩,⟨41784, by decide⟩,⟨41785, by decide⟩,⟨41786, by decide⟩,⟨41787, by decide⟩,⟨41788, by decide⟩,⟨41789, by decide⟩,⟨41790, by decide⟩,⟨41791, by decide⟩,⟨41792, by decide⟩,⟨41793, by decide⟩,⟨41794, by decide⟩]
def part2 : List (Fin 77381) := [⟨41795, by decide⟩,⟨41796, by decide⟩,⟨41797, by decide⟩,⟨41798, by decide⟩,⟨41799, by decide⟩,⟨41800, by decide⟩,⟨41801, by decide⟩,⟨41802, by decide⟩,⟨41803, by decide⟩,⟨41804, by decide⟩,⟨41805, by decide⟩,⟨41806, by decide⟩,⟨41807, by decide⟩,⟨41808, by decide⟩,⟨41809, by decide⟩,⟨41810, by decide⟩]
def part3 : List (Fin 77381) := [⟨41811, by decide⟩,⟨41812, by decide⟩,⟨41813, by decide⟩,⟨41814, by decide⟩,⟨41815, by decide⟩,⟨41816, by decide⟩,⟨41817, by decide⟩,⟨41818, by decide⟩,⟨41819, by decide⟩,⟨41820, by decide⟩,⟨41821, by decide⟩,⟨41822, by decide⟩,⟨41823, by decide⟩,⟨41824, by decide⟩,⟨41825, by decide⟩,⟨41826, by decide⟩]
def part4 : List (Fin 77381) := [⟨41827, by decide⟩,⟨41828, by decide⟩,⟨41829, by decide⟩,⟨41830, by decide⟩,⟨41831, by decide⟩,⟨41832, by decide⟩,⟨41833, by decide⟩,⟨41834, by decide⟩,⟨41835, by decide⟩,⟨41836, by decide⟩,⟨41837, by decide⟩,⟨41838, by decide⟩,⟨41839, by decide⟩,⟨41840, by decide⟩,⟨41841, by decide⟩,⟨41842, by decide⟩]
def part5 : List (Fin 77381) := [⟨41843, by decide⟩,⟨41844, by decide⟩,⟨41845, by decide⟩,⟨41846, by decide⟩,⟨41847, by decide⟩,⟨41848, by decide⟩,⟨41849, by decide⟩,⟨41850, by decide⟩,⟨41851, by decide⟩,⟨41852, by decide⟩,⟨41853, by decide⟩,⟨41854, by decide⟩,⟨41855, by decide⟩,⟨41856, by decide⟩,⟨41857, by decide⟩,⟨41858, by decide⟩]
def part6 : List (Fin 77381) := [⟨41859, by decide⟩,⟨41860, by decide⟩,⟨41861, by decide⟩,⟨41862, by decide⟩,⟨41863, by decide⟩,⟨41864, by decide⟩,⟨41865, by decide⟩,⟨41866, by decide⟩,⟨41867, by decide⟩,⟨41868, by decide⟩,⟨41869, by decide⟩,⟨41870, by decide⟩,⟨41871, by decide⟩,⟨41872, by decide⟩,⟨41873, by decide⟩,⟨41874, by decide⟩]
def part7 : List (Fin 77381) := [⟨41875, by decide⟩,⟨41876, by decide⟩,⟨41877, by decide⟩,⟨41878, by decide⟩,⟨41879, by decide⟩,⟨41880, by decide⟩,⟨41881, by decide⟩,⟨41882, by decide⟩,⟨41883, by decide⟩,⟨41884, by decide⟩,⟨41885, by decide⟩,⟨41886, by decide⟩,⟨41887, by decide⟩,⟨41888, by decide⟩,⟨41889, by decide⟩,⟨41890, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41763 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41763 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41763
