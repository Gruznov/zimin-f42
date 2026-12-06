import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70747`: IDs 70747 … 70874

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70747 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70747
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70747, by decide⟩,⟨70748, by decide⟩,⟨70749, by decide⟩,⟨70750, by decide⟩,⟨70751, by decide⟩,⟨70752, by decide⟩,⟨70753, by decide⟩,⟨70754, by decide⟩,⟨70755, by decide⟩,⟨70756, by decide⟩,⟨70757, by decide⟩,⟨70758, by decide⟩,⟨70759, by decide⟩,⟨70760, by decide⟩,⟨70761, by decide⟩,⟨70762, by decide⟩]
def part1 : List (Fin 77381) := [⟨70763, by decide⟩,⟨70764, by decide⟩,⟨70765, by decide⟩,⟨70766, by decide⟩,⟨70767, by decide⟩,⟨70768, by decide⟩,⟨70769, by decide⟩,⟨70770, by decide⟩,⟨70771, by decide⟩,⟨70772, by decide⟩,⟨70773, by decide⟩,⟨70774, by decide⟩,⟨70775, by decide⟩,⟨70776, by decide⟩,⟨70777, by decide⟩,⟨70778, by decide⟩]
def part2 : List (Fin 77381) := [⟨70779, by decide⟩,⟨70780, by decide⟩,⟨70781, by decide⟩,⟨70782, by decide⟩,⟨70783, by decide⟩,⟨70784, by decide⟩,⟨70785, by decide⟩,⟨70786, by decide⟩,⟨70787, by decide⟩,⟨70788, by decide⟩,⟨70789, by decide⟩,⟨70790, by decide⟩,⟨70791, by decide⟩,⟨70792, by decide⟩,⟨70793, by decide⟩,⟨70794, by decide⟩]
def part3 : List (Fin 77381) := [⟨70795, by decide⟩,⟨70796, by decide⟩,⟨70797, by decide⟩,⟨70798, by decide⟩,⟨70799, by decide⟩,⟨70800, by decide⟩,⟨70801, by decide⟩,⟨70802, by decide⟩,⟨70803, by decide⟩,⟨70804, by decide⟩,⟨70805, by decide⟩,⟨70806, by decide⟩,⟨70807, by decide⟩,⟨70808, by decide⟩,⟨70809, by decide⟩,⟨70810, by decide⟩]
def part4 : List (Fin 77381) := [⟨70811, by decide⟩,⟨70812, by decide⟩,⟨70813, by decide⟩,⟨70814, by decide⟩,⟨70815, by decide⟩,⟨70816, by decide⟩,⟨70817, by decide⟩,⟨70818, by decide⟩,⟨70819, by decide⟩,⟨70820, by decide⟩,⟨70821, by decide⟩,⟨70822, by decide⟩,⟨70823, by decide⟩,⟨70824, by decide⟩,⟨70825, by decide⟩,⟨70826, by decide⟩]
def part5 : List (Fin 77381) := [⟨70827, by decide⟩,⟨70828, by decide⟩,⟨70829, by decide⟩,⟨70830, by decide⟩,⟨70831, by decide⟩,⟨70832, by decide⟩,⟨70833, by decide⟩,⟨70834, by decide⟩,⟨70835, by decide⟩,⟨70836, by decide⟩,⟨70837, by decide⟩,⟨70838, by decide⟩,⟨70839, by decide⟩,⟨70840, by decide⟩,⟨70841, by decide⟩,⟨70842, by decide⟩]
def part6 : List (Fin 77381) := [⟨70843, by decide⟩,⟨70844, by decide⟩,⟨70845, by decide⟩,⟨70846, by decide⟩,⟨70847, by decide⟩,⟨70848, by decide⟩,⟨70849, by decide⟩,⟨70850, by decide⟩,⟨70851, by decide⟩,⟨70852, by decide⟩,⟨70853, by decide⟩,⟨70854, by decide⟩,⟨70855, by decide⟩,⟨70856, by decide⟩,⟨70857, by decide⟩,⟨70858, by decide⟩]
def part7 : List (Fin 77381) := [⟨70859, by decide⟩,⟨70860, by decide⟩,⟨70861, by decide⟩,⟨70862, by decide⟩,⟨70863, by decide⟩,⟨70864, by decide⟩,⟨70865, by decide⟩,⟨70866, by decide⟩,⟨70867, by decide⟩,⟨70868, by decide⟩,⟨70869, by decide⟩,⟨70870, by decide⟩,⟨70871, by decide⟩,⟨70872, by decide⟩,⟨70873, by decide⟩,⟨70874, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70747 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70747 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70747
