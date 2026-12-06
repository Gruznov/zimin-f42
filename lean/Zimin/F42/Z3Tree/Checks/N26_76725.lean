import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N26_76725`: IDs 76725 … 76852

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76725 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N26_76725
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76725, by decide⟩,⟨76726, by decide⟩,⟨76727, by decide⟩,⟨76728, by decide⟩,⟨76729, by decide⟩,⟨76730, by decide⟩,⟨76731, by decide⟩,⟨76732, by decide⟩,⟨76733, by decide⟩,⟨76734, by decide⟩,⟨76735, by decide⟩,⟨76736, by decide⟩,⟨76737, by decide⟩,⟨76738, by decide⟩,⟨76739, by decide⟩,⟨76740, by decide⟩]
def part1 : List (Fin 77381) := [⟨76741, by decide⟩,⟨76742, by decide⟩,⟨76743, by decide⟩,⟨76744, by decide⟩,⟨76745, by decide⟩,⟨76746, by decide⟩,⟨76747, by decide⟩,⟨76748, by decide⟩,⟨76749, by decide⟩,⟨76750, by decide⟩,⟨76751, by decide⟩,⟨76752, by decide⟩,⟨76753, by decide⟩,⟨76754, by decide⟩,⟨76755, by decide⟩,⟨76756, by decide⟩]
def part2 : List (Fin 77381) := [⟨76757, by decide⟩,⟨76758, by decide⟩,⟨76759, by decide⟩,⟨76760, by decide⟩,⟨76761, by decide⟩,⟨76762, by decide⟩,⟨76763, by decide⟩,⟨76764, by decide⟩,⟨76765, by decide⟩,⟨76766, by decide⟩,⟨76767, by decide⟩,⟨76768, by decide⟩,⟨76769, by decide⟩,⟨76770, by decide⟩,⟨76771, by decide⟩,⟨76772, by decide⟩]
def part3 : List (Fin 77381) := [⟨76773, by decide⟩,⟨76774, by decide⟩,⟨76775, by decide⟩,⟨76776, by decide⟩,⟨76777, by decide⟩,⟨76778, by decide⟩,⟨76779, by decide⟩,⟨76780, by decide⟩,⟨76781, by decide⟩,⟨76782, by decide⟩,⟨76783, by decide⟩,⟨76784, by decide⟩,⟨76785, by decide⟩,⟨76786, by decide⟩,⟨76787, by decide⟩,⟨76788, by decide⟩]
def part4 : List (Fin 77381) := [⟨76789, by decide⟩,⟨76790, by decide⟩,⟨76791, by decide⟩,⟨76792, by decide⟩,⟨76793, by decide⟩,⟨76794, by decide⟩,⟨76795, by decide⟩,⟨76796, by decide⟩,⟨76797, by decide⟩,⟨76798, by decide⟩,⟨76799, by decide⟩,⟨76800, by decide⟩,⟨76801, by decide⟩,⟨76802, by decide⟩,⟨76803, by decide⟩,⟨76804, by decide⟩]
def part5 : List (Fin 77381) := [⟨76805, by decide⟩,⟨76806, by decide⟩,⟨76807, by decide⟩,⟨76808, by decide⟩,⟨76809, by decide⟩,⟨76810, by decide⟩,⟨76811, by decide⟩,⟨76812, by decide⟩,⟨76813, by decide⟩,⟨76814, by decide⟩,⟨76815, by decide⟩,⟨76816, by decide⟩,⟨76817, by decide⟩,⟨76818, by decide⟩,⟨76819, by decide⟩,⟨76820, by decide⟩]
def part6 : List (Fin 77381) := [⟨76821, by decide⟩,⟨76822, by decide⟩,⟨76823, by decide⟩,⟨76824, by decide⟩,⟨76825, by decide⟩,⟨76826, by decide⟩,⟨76827, by decide⟩,⟨76828, by decide⟩,⟨76829, by decide⟩,⟨76830, by decide⟩,⟨76831, by decide⟩,⟨76832, by decide⟩,⟨76833, by decide⟩,⟨76834, by decide⟩,⟨76835, by decide⟩,⟨76836, by decide⟩]
def part7 : List (Fin 77381) := [⟨76837, by decide⟩,⟨76838, by decide⟩,⟨76839, by decide⟩,⟨76840, by decide⟩,⟨76841, by decide⟩,⟨76842, by decide⟩,⟨76843, by decide⟩,⟨76844, by decide⟩,⟨76845, by decide⟩,⟨76846, by decide⟩,⟨76847, by decide⟩,⟨76848, by decide⟩,⟨76849, by decide⟩,⟨76850, by decide⟩,⟨76851, by decide⟩,⟨76852, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76725 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76725 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N26_76725
