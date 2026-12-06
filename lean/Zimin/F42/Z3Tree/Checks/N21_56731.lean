import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56731`: IDs 56731 … 56858

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56731 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56731
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56731, by decide⟩,⟨56732, by decide⟩,⟨56733, by decide⟩,⟨56734, by decide⟩,⟨56735, by decide⟩,⟨56736, by decide⟩,⟨56737, by decide⟩,⟨56738, by decide⟩,⟨56739, by decide⟩,⟨56740, by decide⟩,⟨56741, by decide⟩,⟨56742, by decide⟩,⟨56743, by decide⟩,⟨56744, by decide⟩,⟨56745, by decide⟩,⟨56746, by decide⟩]
def part1 : List (Fin 77381) := [⟨56747, by decide⟩,⟨56748, by decide⟩,⟨56749, by decide⟩,⟨56750, by decide⟩,⟨56751, by decide⟩,⟨56752, by decide⟩,⟨56753, by decide⟩,⟨56754, by decide⟩,⟨56755, by decide⟩,⟨56756, by decide⟩,⟨56757, by decide⟩,⟨56758, by decide⟩,⟨56759, by decide⟩,⟨56760, by decide⟩,⟨56761, by decide⟩,⟨56762, by decide⟩]
def part2 : List (Fin 77381) := [⟨56763, by decide⟩,⟨56764, by decide⟩,⟨56765, by decide⟩,⟨56766, by decide⟩,⟨56767, by decide⟩,⟨56768, by decide⟩,⟨56769, by decide⟩,⟨56770, by decide⟩,⟨56771, by decide⟩,⟨56772, by decide⟩,⟨56773, by decide⟩,⟨56774, by decide⟩,⟨56775, by decide⟩,⟨56776, by decide⟩,⟨56777, by decide⟩,⟨56778, by decide⟩]
def part3 : List (Fin 77381) := [⟨56779, by decide⟩,⟨56780, by decide⟩,⟨56781, by decide⟩,⟨56782, by decide⟩,⟨56783, by decide⟩,⟨56784, by decide⟩,⟨56785, by decide⟩,⟨56786, by decide⟩,⟨56787, by decide⟩,⟨56788, by decide⟩,⟨56789, by decide⟩,⟨56790, by decide⟩,⟨56791, by decide⟩,⟨56792, by decide⟩,⟨56793, by decide⟩,⟨56794, by decide⟩]
def part4 : List (Fin 77381) := [⟨56795, by decide⟩,⟨56796, by decide⟩,⟨56797, by decide⟩,⟨56798, by decide⟩,⟨56799, by decide⟩,⟨56800, by decide⟩,⟨56801, by decide⟩,⟨56802, by decide⟩,⟨56803, by decide⟩,⟨56804, by decide⟩,⟨56805, by decide⟩,⟨56806, by decide⟩,⟨56807, by decide⟩,⟨56808, by decide⟩,⟨56809, by decide⟩,⟨56810, by decide⟩]
def part5 : List (Fin 77381) := [⟨56811, by decide⟩,⟨56812, by decide⟩,⟨56813, by decide⟩,⟨56814, by decide⟩,⟨56815, by decide⟩,⟨56816, by decide⟩,⟨56817, by decide⟩,⟨56818, by decide⟩,⟨56819, by decide⟩,⟨56820, by decide⟩,⟨56821, by decide⟩,⟨56822, by decide⟩,⟨56823, by decide⟩,⟨56824, by decide⟩,⟨56825, by decide⟩,⟨56826, by decide⟩]
def part6 : List (Fin 77381) := [⟨56827, by decide⟩,⟨56828, by decide⟩,⟨56829, by decide⟩,⟨56830, by decide⟩,⟨56831, by decide⟩,⟨56832, by decide⟩,⟨56833, by decide⟩,⟨56834, by decide⟩,⟨56835, by decide⟩,⟨56836, by decide⟩,⟨56837, by decide⟩,⟨56838, by decide⟩,⟨56839, by decide⟩,⟨56840, by decide⟩,⟨56841, by decide⟩,⟨56842, by decide⟩]
def part7 : List (Fin 77381) := [⟨56843, by decide⟩,⟨56844, by decide⟩,⟨56845, by decide⟩,⟨56846, by decide⟩,⟨56847, by decide⟩,⟨56848, by decide⟩,⟨56849, by decide⟩,⟨56850, by decide⟩,⟨56851, by decide⟩,⟨56852, by decide⟩,⟨56853, by decide⟩,⟨56854, by decide⟩,⟨56855, by decide⟩,⟨56856, by decide⟩,⟨56857, by decide⟩,⟨56858, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56731 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56731 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56731
