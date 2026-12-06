import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66755`: IDs 66755 … 66882

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66755 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66755
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66755, by decide⟩,⟨66756, by decide⟩,⟨66757, by decide⟩,⟨66758, by decide⟩,⟨66759, by decide⟩,⟨66760, by decide⟩,⟨66761, by decide⟩,⟨66762, by decide⟩,⟨66763, by decide⟩,⟨66764, by decide⟩,⟨66765, by decide⟩,⟨66766, by decide⟩,⟨66767, by decide⟩,⟨66768, by decide⟩,⟨66769, by decide⟩,⟨66770, by decide⟩]
def part1 : List (Fin 77381) := [⟨66771, by decide⟩,⟨66772, by decide⟩,⟨66773, by decide⟩,⟨66774, by decide⟩,⟨66775, by decide⟩,⟨66776, by decide⟩,⟨66777, by decide⟩,⟨66778, by decide⟩,⟨66779, by decide⟩,⟨66780, by decide⟩,⟨66781, by decide⟩,⟨66782, by decide⟩,⟨66783, by decide⟩,⟨66784, by decide⟩,⟨66785, by decide⟩,⟨66786, by decide⟩]
def part2 : List (Fin 77381) := [⟨66787, by decide⟩,⟨66788, by decide⟩,⟨66789, by decide⟩,⟨66790, by decide⟩,⟨66791, by decide⟩,⟨66792, by decide⟩,⟨66793, by decide⟩,⟨66794, by decide⟩,⟨66795, by decide⟩,⟨66796, by decide⟩,⟨66797, by decide⟩,⟨66798, by decide⟩,⟨66799, by decide⟩,⟨66800, by decide⟩,⟨66801, by decide⟩,⟨66802, by decide⟩]
def part3 : List (Fin 77381) := [⟨66803, by decide⟩,⟨66804, by decide⟩,⟨66805, by decide⟩,⟨66806, by decide⟩,⟨66807, by decide⟩,⟨66808, by decide⟩,⟨66809, by decide⟩,⟨66810, by decide⟩,⟨66811, by decide⟩,⟨66812, by decide⟩,⟨66813, by decide⟩,⟨66814, by decide⟩,⟨66815, by decide⟩,⟨66816, by decide⟩,⟨66817, by decide⟩,⟨66818, by decide⟩]
def part4 : List (Fin 77381) := [⟨66819, by decide⟩,⟨66820, by decide⟩,⟨66821, by decide⟩,⟨66822, by decide⟩,⟨66823, by decide⟩,⟨66824, by decide⟩,⟨66825, by decide⟩,⟨66826, by decide⟩,⟨66827, by decide⟩,⟨66828, by decide⟩,⟨66829, by decide⟩,⟨66830, by decide⟩,⟨66831, by decide⟩,⟨66832, by decide⟩,⟨66833, by decide⟩,⟨66834, by decide⟩]
def part5 : List (Fin 77381) := [⟨66835, by decide⟩,⟨66836, by decide⟩,⟨66837, by decide⟩,⟨66838, by decide⟩,⟨66839, by decide⟩,⟨66840, by decide⟩,⟨66841, by decide⟩,⟨66842, by decide⟩,⟨66843, by decide⟩,⟨66844, by decide⟩,⟨66845, by decide⟩,⟨66846, by decide⟩,⟨66847, by decide⟩,⟨66848, by decide⟩,⟨66849, by decide⟩,⟨66850, by decide⟩]
def part6 : List (Fin 77381) := [⟨66851, by decide⟩,⟨66852, by decide⟩,⟨66853, by decide⟩,⟨66854, by decide⟩,⟨66855, by decide⟩,⟨66856, by decide⟩,⟨66857, by decide⟩,⟨66858, by decide⟩,⟨66859, by decide⟩,⟨66860, by decide⟩,⟨66861, by decide⟩,⟨66862, by decide⟩,⟨66863, by decide⟩,⟨66864, by decide⟩,⟨66865, by decide⟩,⟨66866, by decide⟩]
def part7 : List (Fin 77381) := [⟨66867, by decide⟩,⟨66868, by decide⟩,⟨66869, by decide⟩,⟨66870, by decide⟩,⟨66871, by decide⟩,⟨66872, by decide⟩,⟨66873, by decide⟩,⟨66874, by decide⟩,⟨66875, by decide⟩,⟨66876, by decide⟩,⟨66877, by decide⟩,⟨66878, by decide⟩,⟨66879, by decide⟩,⟨66880, by decide⟩,⟨66881, by decide⟩,⟨66882, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66755 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66755 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66755
