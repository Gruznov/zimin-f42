import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14743`: IDs 14743 … 14870

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14743 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14743
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14743, by decide⟩,⟨14744, by decide⟩,⟨14745, by decide⟩,⟨14746, by decide⟩,⟨14747, by decide⟩,⟨14748, by decide⟩,⟨14749, by decide⟩,⟨14750, by decide⟩,⟨14751, by decide⟩,⟨14752, by decide⟩,⟨14753, by decide⟩,⟨14754, by decide⟩,⟨14755, by decide⟩,⟨14756, by decide⟩,⟨14757, by decide⟩,⟨14758, by decide⟩]
def part1 : List (Fin 77381) := [⟨14759, by decide⟩,⟨14760, by decide⟩,⟨14761, by decide⟩,⟨14762, by decide⟩,⟨14763, by decide⟩,⟨14764, by decide⟩,⟨14765, by decide⟩,⟨14766, by decide⟩,⟨14767, by decide⟩,⟨14768, by decide⟩,⟨14769, by decide⟩,⟨14770, by decide⟩,⟨14771, by decide⟩,⟨14772, by decide⟩,⟨14773, by decide⟩,⟨14774, by decide⟩]
def part2 : List (Fin 77381) := [⟨14775, by decide⟩,⟨14776, by decide⟩,⟨14777, by decide⟩,⟨14778, by decide⟩,⟨14779, by decide⟩,⟨14780, by decide⟩,⟨14781, by decide⟩,⟨14782, by decide⟩,⟨14783, by decide⟩,⟨14784, by decide⟩,⟨14785, by decide⟩,⟨14786, by decide⟩,⟨14787, by decide⟩,⟨14788, by decide⟩,⟨14789, by decide⟩,⟨14790, by decide⟩]
def part3 : List (Fin 77381) := [⟨14791, by decide⟩,⟨14792, by decide⟩,⟨14793, by decide⟩,⟨14794, by decide⟩,⟨14795, by decide⟩,⟨14796, by decide⟩,⟨14797, by decide⟩,⟨14798, by decide⟩,⟨14799, by decide⟩,⟨14800, by decide⟩,⟨14801, by decide⟩,⟨14802, by decide⟩,⟨14803, by decide⟩,⟨14804, by decide⟩,⟨14805, by decide⟩,⟨14806, by decide⟩]
def part4 : List (Fin 77381) := [⟨14807, by decide⟩,⟨14808, by decide⟩,⟨14809, by decide⟩,⟨14810, by decide⟩,⟨14811, by decide⟩,⟨14812, by decide⟩,⟨14813, by decide⟩,⟨14814, by decide⟩,⟨14815, by decide⟩,⟨14816, by decide⟩,⟨14817, by decide⟩,⟨14818, by decide⟩,⟨14819, by decide⟩,⟨14820, by decide⟩,⟨14821, by decide⟩,⟨14822, by decide⟩]
def part5 : List (Fin 77381) := [⟨14823, by decide⟩,⟨14824, by decide⟩,⟨14825, by decide⟩,⟨14826, by decide⟩,⟨14827, by decide⟩,⟨14828, by decide⟩,⟨14829, by decide⟩,⟨14830, by decide⟩,⟨14831, by decide⟩,⟨14832, by decide⟩,⟨14833, by decide⟩,⟨14834, by decide⟩,⟨14835, by decide⟩,⟨14836, by decide⟩,⟨14837, by decide⟩,⟨14838, by decide⟩]
def part6 : List (Fin 77381) := [⟨14839, by decide⟩,⟨14840, by decide⟩,⟨14841, by decide⟩,⟨14842, by decide⟩,⟨14843, by decide⟩,⟨14844, by decide⟩,⟨14845, by decide⟩,⟨14846, by decide⟩,⟨14847, by decide⟩,⟨14848, by decide⟩,⟨14849, by decide⟩,⟨14850, by decide⟩,⟨14851, by decide⟩,⟨14852, by decide⟩,⟨14853, by decide⟩,⟨14854, by decide⟩]
def part7 : List (Fin 77381) := [⟨14855, by decide⟩,⟨14856, by decide⟩,⟨14857, by decide⟩,⟨14858, by decide⟩,⟨14859, by decide⟩,⟨14860, by decide⟩,⟨14861, by decide⟩,⟨14862, by decide⟩,⟨14863, by decide⟩,⟨14864, by decide⟩,⟨14865, by decide⟩,⟨14866, by decide⟩,⟨14867, by decide⟩,⟨14868, by decide⟩,⟨14869, by decide⟩,⟨14870, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14743 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14743 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14743
