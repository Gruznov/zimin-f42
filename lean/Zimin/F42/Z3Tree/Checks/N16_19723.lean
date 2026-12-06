import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19723`: IDs 19723 … 19850

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19723 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19723
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19723, by decide⟩,⟨19724, by decide⟩,⟨19725, by decide⟩,⟨19726, by decide⟩,⟨19727, by decide⟩,⟨19728, by decide⟩,⟨19729, by decide⟩,⟨19730, by decide⟩,⟨19731, by decide⟩,⟨19732, by decide⟩,⟨19733, by decide⟩,⟨19734, by decide⟩,⟨19735, by decide⟩,⟨19736, by decide⟩,⟨19737, by decide⟩,⟨19738, by decide⟩]
def part1 : List (Fin 77381) := [⟨19739, by decide⟩,⟨19740, by decide⟩,⟨19741, by decide⟩,⟨19742, by decide⟩,⟨19743, by decide⟩,⟨19744, by decide⟩,⟨19745, by decide⟩,⟨19746, by decide⟩,⟨19747, by decide⟩,⟨19748, by decide⟩,⟨19749, by decide⟩,⟨19750, by decide⟩,⟨19751, by decide⟩,⟨19752, by decide⟩,⟨19753, by decide⟩,⟨19754, by decide⟩]
def part2 : List (Fin 77381) := [⟨19755, by decide⟩,⟨19756, by decide⟩,⟨19757, by decide⟩,⟨19758, by decide⟩,⟨19759, by decide⟩,⟨19760, by decide⟩,⟨19761, by decide⟩,⟨19762, by decide⟩,⟨19763, by decide⟩,⟨19764, by decide⟩,⟨19765, by decide⟩,⟨19766, by decide⟩,⟨19767, by decide⟩,⟨19768, by decide⟩,⟨19769, by decide⟩,⟨19770, by decide⟩]
def part3 : List (Fin 77381) := [⟨19771, by decide⟩,⟨19772, by decide⟩,⟨19773, by decide⟩,⟨19774, by decide⟩,⟨19775, by decide⟩,⟨19776, by decide⟩,⟨19777, by decide⟩,⟨19778, by decide⟩,⟨19779, by decide⟩,⟨19780, by decide⟩,⟨19781, by decide⟩,⟨19782, by decide⟩,⟨19783, by decide⟩,⟨19784, by decide⟩,⟨19785, by decide⟩,⟨19786, by decide⟩]
def part4 : List (Fin 77381) := [⟨19787, by decide⟩,⟨19788, by decide⟩,⟨19789, by decide⟩,⟨19790, by decide⟩,⟨19791, by decide⟩,⟨19792, by decide⟩,⟨19793, by decide⟩,⟨19794, by decide⟩,⟨19795, by decide⟩,⟨19796, by decide⟩,⟨19797, by decide⟩,⟨19798, by decide⟩,⟨19799, by decide⟩,⟨19800, by decide⟩,⟨19801, by decide⟩,⟨19802, by decide⟩]
def part5 : List (Fin 77381) := [⟨19803, by decide⟩,⟨19804, by decide⟩,⟨19805, by decide⟩,⟨19806, by decide⟩,⟨19807, by decide⟩,⟨19808, by decide⟩,⟨19809, by decide⟩,⟨19810, by decide⟩,⟨19811, by decide⟩,⟨19812, by decide⟩,⟨19813, by decide⟩,⟨19814, by decide⟩,⟨19815, by decide⟩,⟨19816, by decide⟩,⟨19817, by decide⟩,⟨19818, by decide⟩]
def part6 : List (Fin 77381) := [⟨19819, by decide⟩,⟨19820, by decide⟩,⟨19821, by decide⟩,⟨19822, by decide⟩,⟨19823, by decide⟩,⟨19824, by decide⟩,⟨19825, by decide⟩,⟨19826, by decide⟩,⟨19827, by decide⟩,⟨19828, by decide⟩,⟨19829, by decide⟩,⟨19830, by decide⟩,⟨19831, by decide⟩,⟨19832, by decide⟩,⟨19833, by decide⟩,⟨19834, by decide⟩]
def part7 : List (Fin 77381) := [⟨19835, by decide⟩,⟨19836, by decide⟩,⟨19837, by decide⟩,⟨19838, by decide⟩,⟨19839, by decide⟩,⟨19840, by decide⟩,⟨19841, by decide⟩,⟨19842, by decide⟩,⟨19843, by decide⟩,⟨19844, by decide⟩,⟨19845, by decide⟩,⟨19846, by decide⟩,⟨19847, by decide⟩,⟨19848, by decide⟩,⟨19849, by decide⟩,⟨19850, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19723 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19723 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19723
