import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22761`: IDs 22761 … 22888

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22761 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22761
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22761, by decide⟩,⟨22762, by decide⟩,⟨22763, by decide⟩,⟨22764, by decide⟩,⟨22765, by decide⟩,⟨22766, by decide⟩,⟨22767, by decide⟩,⟨22768, by decide⟩,⟨22769, by decide⟩,⟨22770, by decide⟩,⟨22771, by decide⟩,⟨22772, by decide⟩,⟨22773, by decide⟩,⟨22774, by decide⟩,⟨22775, by decide⟩,⟨22776, by decide⟩]
def part1 : List (Fin 77381) := [⟨22777, by decide⟩,⟨22778, by decide⟩,⟨22779, by decide⟩,⟨22780, by decide⟩,⟨22781, by decide⟩,⟨22782, by decide⟩,⟨22783, by decide⟩,⟨22784, by decide⟩,⟨22785, by decide⟩,⟨22786, by decide⟩,⟨22787, by decide⟩,⟨22788, by decide⟩,⟨22789, by decide⟩,⟨22790, by decide⟩,⟨22791, by decide⟩,⟨22792, by decide⟩]
def part2 : List (Fin 77381) := [⟨22793, by decide⟩,⟨22794, by decide⟩,⟨22795, by decide⟩,⟨22796, by decide⟩,⟨22797, by decide⟩,⟨22798, by decide⟩,⟨22799, by decide⟩,⟨22800, by decide⟩,⟨22801, by decide⟩,⟨22802, by decide⟩,⟨22803, by decide⟩,⟨22804, by decide⟩,⟨22805, by decide⟩,⟨22806, by decide⟩,⟨22807, by decide⟩,⟨22808, by decide⟩]
def part3 : List (Fin 77381) := [⟨22809, by decide⟩,⟨22810, by decide⟩,⟨22811, by decide⟩,⟨22812, by decide⟩,⟨22813, by decide⟩,⟨22814, by decide⟩,⟨22815, by decide⟩,⟨22816, by decide⟩,⟨22817, by decide⟩,⟨22818, by decide⟩,⟨22819, by decide⟩,⟨22820, by decide⟩,⟨22821, by decide⟩,⟨22822, by decide⟩,⟨22823, by decide⟩,⟨22824, by decide⟩]
def part4 : List (Fin 77381) := [⟨22825, by decide⟩,⟨22826, by decide⟩,⟨22827, by decide⟩,⟨22828, by decide⟩,⟨22829, by decide⟩,⟨22830, by decide⟩,⟨22831, by decide⟩,⟨22832, by decide⟩,⟨22833, by decide⟩,⟨22834, by decide⟩,⟨22835, by decide⟩,⟨22836, by decide⟩,⟨22837, by decide⟩,⟨22838, by decide⟩,⟨22839, by decide⟩,⟨22840, by decide⟩]
def part5 : List (Fin 77381) := [⟨22841, by decide⟩,⟨22842, by decide⟩,⟨22843, by decide⟩,⟨22844, by decide⟩,⟨22845, by decide⟩,⟨22846, by decide⟩,⟨22847, by decide⟩,⟨22848, by decide⟩,⟨22849, by decide⟩,⟨22850, by decide⟩,⟨22851, by decide⟩,⟨22852, by decide⟩,⟨22853, by decide⟩,⟨22854, by decide⟩,⟨22855, by decide⟩,⟨22856, by decide⟩]
def part6 : List (Fin 77381) := [⟨22857, by decide⟩,⟨22858, by decide⟩,⟨22859, by decide⟩,⟨22860, by decide⟩,⟨22861, by decide⟩,⟨22862, by decide⟩,⟨22863, by decide⟩,⟨22864, by decide⟩,⟨22865, by decide⟩,⟨22866, by decide⟩,⟨22867, by decide⟩,⟨22868, by decide⟩,⟨22869, by decide⟩,⟨22870, by decide⟩,⟨22871, by decide⟩,⟨22872, by decide⟩]
def part7 : List (Fin 77381) := [⟨22873, by decide⟩,⟨22874, by decide⟩,⟨22875, by decide⟩,⟨22876, by decide⟩,⟨22877, by decide⟩,⟨22878, by decide⟩,⟨22879, by decide⟩,⟨22880, by decide⟩,⟨22881, by decide⟩,⟨22882, by decide⟩,⟨22883, by decide⟩,⟨22884, by decide⟩,⟨22885, by decide⟩,⟨22886, by decide⟩,⟨22887, by decide⟩,⟨22888, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22761 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22761 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22761
