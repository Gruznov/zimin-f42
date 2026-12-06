import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27753`: IDs 27753 … 27880

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27753 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27753
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27753, by decide⟩,⟨27754, by decide⟩,⟨27755, by decide⟩,⟨27756, by decide⟩,⟨27757, by decide⟩,⟨27758, by decide⟩,⟨27759, by decide⟩,⟨27760, by decide⟩,⟨27761, by decide⟩,⟨27762, by decide⟩,⟨27763, by decide⟩,⟨27764, by decide⟩,⟨27765, by decide⟩,⟨27766, by decide⟩,⟨27767, by decide⟩,⟨27768, by decide⟩]
def part1 : List (Fin 77381) := [⟨27769, by decide⟩,⟨27770, by decide⟩,⟨27771, by decide⟩,⟨27772, by decide⟩,⟨27773, by decide⟩,⟨27774, by decide⟩,⟨27775, by decide⟩,⟨27776, by decide⟩,⟨27777, by decide⟩,⟨27778, by decide⟩,⟨27779, by decide⟩,⟨27780, by decide⟩,⟨27781, by decide⟩,⟨27782, by decide⟩,⟨27783, by decide⟩,⟨27784, by decide⟩]
def part2 : List (Fin 77381) := [⟨27785, by decide⟩,⟨27786, by decide⟩,⟨27787, by decide⟩,⟨27788, by decide⟩,⟨27789, by decide⟩,⟨27790, by decide⟩,⟨27791, by decide⟩,⟨27792, by decide⟩,⟨27793, by decide⟩,⟨27794, by decide⟩,⟨27795, by decide⟩,⟨27796, by decide⟩,⟨27797, by decide⟩,⟨27798, by decide⟩,⟨27799, by decide⟩,⟨27800, by decide⟩]
def part3 : List (Fin 77381) := [⟨27801, by decide⟩,⟨27802, by decide⟩,⟨27803, by decide⟩,⟨27804, by decide⟩,⟨27805, by decide⟩,⟨27806, by decide⟩,⟨27807, by decide⟩,⟨27808, by decide⟩,⟨27809, by decide⟩,⟨27810, by decide⟩,⟨27811, by decide⟩,⟨27812, by decide⟩,⟨27813, by decide⟩,⟨27814, by decide⟩,⟨27815, by decide⟩,⟨27816, by decide⟩]
def part4 : List (Fin 77381) := [⟨27817, by decide⟩,⟨27818, by decide⟩,⟨27819, by decide⟩,⟨27820, by decide⟩,⟨27821, by decide⟩,⟨27822, by decide⟩,⟨27823, by decide⟩,⟨27824, by decide⟩,⟨27825, by decide⟩,⟨27826, by decide⟩,⟨27827, by decide⟩,⟨27828, by decide⟩,⟨27829, by decide⟩,⟨27830, by decide⟩,⟨27831, by decide⟩,⟨27832, by decide⟩]
def part5 : List (Fin 77381) := [⟨27833, by decide⟩,⟨27834, by decide⟩,⟨27835, by decide⟩,⟨27836, by decide⟩,⟨27837, by decide⟩,⟨27838, by decide⟩,⟨27839, by decide⟩,⟨27840, by decide⟩,⟨27841, by decide⟩,⟨27842, by decide⟩,⟨27843, by decide⟩,⟨27844, by decide⟩,⟨27845, by decide⟩,⟨27846, by decide⟩,⟨27847, by decide⟩,⟨27848, by decide⟩]
def part6 : List (Fin 77381) := [⟨27849, by decide⟩,⟨27850, by decide⟩,⟨27851, by decide⟩,⟨27852, by decide⟩,⟨27853, by decide⟩,⟨27854, by decide⟩,⟨27855, by decide⟩,⟨27856, by decide⟩,⟨27857, by decide⟩,⟨27858, by decide⟩,⟨27859, by decide⟩,⟨27860, by decide⟩,⟨27861, by decide⟩,⟨27862, by decide⟩,⟨27863, by decide⟩,⟨27864, by decide⟩]
def part7 : List (Fin 77381) := [⟨27865, by decide⟩,⟨27866, by decide⟩,⟨27867, by decide⟩,⟨27868, by decide⟩,⟨27869, by decide⟩,⟨27870, by decide⟩,⟨27871, by decide⟩,⟨27872, by decide⟩,⟨27873, by decide⟩,⟨27874, by decide⟩,⟨27875, by decide⟩,⟨27876, by decide⟩,⟨27877, by decide⟩,⟨27878, by decide⟩,⟨27879, by decide⟩,⟨27880, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27753 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27753 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27753
