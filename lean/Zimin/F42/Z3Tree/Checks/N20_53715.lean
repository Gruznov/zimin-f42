import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53715`: IDs 53715 … 53842

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53715 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53715
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53715, by decide⟩,⟨53716, by decide⟩,⟨53717, by decide⟩,⟨53718, by decide⟩,⟨53719, by decide⟩,⟨53720, by decide⟩,⟨53721, by decide⟩,⟨53722, by decide⟩,⟨53723, by decide⟩,⟨53724, by decide⟩,⟨53725, by decide⟩,⟨53726, by decide⟩,⟨53727, by decide⟩,⟨53728, by decide⟩,⟨53729, by decide⟩,⟨53730, by decide⟩]
def part1 : List (Fin 77381) := [⟨53731, by decide⟩,⟨53732, by decide⟩,⟨53733, by decide⟩,⟨53734, by decide⟩,⟨53735, by decide⟩,⟨53736, by decide⟩,⟨53737, by decide⟩,⟨53738, by decide⟩,⟨53739, by decide⟩,⟨53740, by decide⟩,⟨53741, by decide⟩,⟨53742, by decide⟩,⟨53743, by decide⟩,⟨53744, by decide⟩,⟨53745, by decide⟩,⟨53746, by decide⟩]
def part2 : List (Fin 77381) := [⟨53747, by decide⟩,⟨53748, by decide⟩,⟨53749, by decide⟩,⟨53750, by decide⟩,⟨53751, by decide⟩,⟨53752, by decide⟩,⟨53753, by decide⟩,⟨53754, by decide⟩,⟨53755, by decide⟩,⟨53756, by decide⟩,⟨53757, by decide⟩,⟨53758, by decide⟩,⟨53759, by decide⟩,⟨53760, by decide⟩,⟨53761, by decide⟩,⟨53762, by decide⟩]
def part3 : List (Fin 77381) := [⟨53763, by decide⟩,⟨53764, by decide⟩,⟨53765, by decide⟩,⟨53766, by decide⟩,⟨53767, by decide⟩,⟨53768, by decide⟩,⟨53769, by decide⟩,⟨53770, by decide⟩,⟨53771, by decide⟩,⟨53772, by decide⟩,⟨53773, by decide⟩,⟨53774, by decide⟩,⟨53775, by decide⟩,⟨53776, by decide⟩,⟨53777, by decide⟩,⟨53778, by decide⟩]
def part4 : List (Fin 77381) := [⟨53779, by decide⟩,⟨53780, by decide⟩,⟨53781, by decide⟩,⟨53782, by decide⟩,⟨53783, by decide⟩,⟨53784, by decide⟩,⟨53785, by decide⟩,⟨53786, by decide⟩,⟨53787, by decide⟩,⟨53788, by decide⟩,⟨53789, by decide⟩,⟨53790, by decide⟩,⟨53791, by decide⟩,⟨53792, by decide⟩,⟨53793, by decide⟩,⟨53794, by decide⟩]
def part5 : List (Fin 77381) := [⟨53795, by decide⟩,⟨53796, by decide⟩,⟨53797, by decide⟩,⟨53798, by decide⟩,⟨53799, by decide⟩,⟨53800, by decide⟩,⟨53801, by decide⟩,⟨53802, by decide⟩,⟨53803, by decide⟩,⟨53804, by decide⟩,⟨53805, by decide⟩,⟨53806, by decide⟩,⟨53807, by decide⟩,⟨53808, by decide⟩,⟨53809, by decide⟩,⟨53810, by decide⟩]
def part6 : List (Fin 77381) := [⟨53811, by decide⟩,⟨53812, by decide⟩,⟨53813, by decide⟩,⟨53814, by decide⟩,⟨53815, by decide⟩,⟨53816, by decide⟩,⟨53817, by decide⟩,⟨53818, by decide⟩,⟨53819, by decide⟩,⟨53820, by decide⟩,⟨53821, by decide⟩,⟨53822, by decide⟩,⟨53823, by decide⟩,⟨53824, by decide⟩,⟨53825, by decide⟩,⟨53826, by decide⟩]
def part7 : List (Fin 77381) := [⟨53827, by decide⟩,⟨53828, by decide⟩,⟨53829, by decide⟩,⟨53830, by decide⟩,⟨53831, by decide⟩,⟨53832, by decide⟩,⟨53833, by decide⟩,⟨53834, by decide⟩,⟨53835, by decide⟩,⟨53836, by decide⟩,⟨53837, by decide⟩,⟨53838, by decide⟩,⟨53839, by decide⟩,⟨53840, by decide⟩,⟨53841, by decide⟩,⟨53842, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53715 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53715 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53715
