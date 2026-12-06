import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_15755`: IDs 15755 … 15882

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 15755 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_15755
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨15755, by decide⟩,⟨15756, by decide⟩,⟨15757, by decide⟩,⟨15758, by decide⟩,⟨15759, by decide⟩,⟨15760, by decide⟩,⟨15761, by decide⟩,⟨15762, by decide⟩,⟨15763, by decide⟩,⟨15764, by decide⟩,⟨15765, by decide⟩,⟨15766, by decide⟩,⟨15767, by decide⟩,⟨15768, by decide⟩,⟨15769, by decide⟩,⟨15770, by decide⟩]
def part1 : List (Fin 77381) := [⟨15771, by decide⟩,⟨15772, by decide⟩,⟨15773, by decide⟩,⟨15774, by decide⟩,⟨15775, by decide⟩,⟨15776, by decide⟩,⟨15777, by decide⟩,⟨15778, by decide⟩,⟨15779, by decide⟩,⟨15780, by decide⟩,⟨15781, by decide⟩,⟨15782, by decide⟩,⟨15783, by decide⟩,⟨15784, by decide⟩,⟨15785, by decide⟩,⟨15786, by decide⟩]
def part2 : List (Fin 77381) := [⟨15787, by decide⟩,⟨15788, by decide⟩,⟨15789, by decide⟩,⟨15790, by decide⟩,⟨15791, by decide⟩,⟨15792, by decide⟩,⟨15793, by decide⟩,⟨15794, by decide⟩,⟨15795, by decide⟩,⟨15796, by decide⟩,⟨15797, by decide⟩,⟨15798, by decide⟩,⟨15799, by decide⟩,⟨15800, by decide⟩,⟨15801, by decide⟩,⟨15802, by decide⟩]
def part3 : List (Fin 77381) := [⟨15803, by decide⟩,⟨15804, by decide⟩,⟨15805, by decide⟩,⟨15806, by decide⟩,⟨15807, by decide⟩,⟨15808, by decide⟩,⟨15809, by decide⟩,⟨15810, by decide⟩,⟨15811, by decide⟩,⟨15812, by decide⟩,⟨15813, by decide⟩,⟨15814, by decide⟩,⟨15815, by decide⟩,⟨15816, by decide⟩,⟨15817, by decide⟩,⟨15818, by decide⟩]
def part4 : List (Fin 77381) := [⟨15819, by decide⟩,⟨15820, by decide⟩,⟨15821, by decide⟩,⟨15822, by decide⟩,⟨15823, by decide⟩,⟨15824, by decide⟩,⟨15825, by decide⟩,⟨15826, by decide⟩,⟨15827, by decide⟩,⟨15828, by decide⟩,⟨15829, by decide⟩,⟨15830, by decide⟩,⟨15831, by decide⟩,⟨15832, by decide⟩,⟨15833, by decide⟩,⟨15834, by decide⟩]
def part5 : List (Fin 77381) := [⟨15835, by decide⟩,⟨15836, by decide⟩,⟨15837, by decide⟩,⟨15838, by decide⟩,⟨15839, by decide⟩,⟨15840, by decide⟩,⟨15841, by decide⟩,⟨15842, by decide⟩,⟨15843, by decide⟩,⟨15844, by decide⟩,⟨15845, by decide⟩,⟨15846, by decide⟩,⟨15847, by decide⟩,⟨15848, by decide⟩,⟨15849, by decide⟩,⟨15850, by decide⟩]
def part6 : List (Fin 77381) := [⟨15851, by decide⟩,⟨15852, by decide⟩,⟨15853, by decide⟩,⟨15854, by decide⟩,⟨15855, by decide⟩,⟨15856, by decide⟩,⟨15857, by decide⟩,⟨15858, by decide⟩,⟨15859, by decide⟩,⟨15860, by decide⟩,⟨15861, by decide⟩,⟨15862, by decide⟩,⟨15863, by decide⟩,⟨15864, by decide⟩,⟨15865, by decide⟩,⟨15866, by decide⟩]
def part7 : List (Fin 77381) := [⟨15867, by decide⟩,⟨15868, by decide⟩,⟨15869, by decide⟩,⟨15870, by decide⟩,⟨15871, by decide⟩,⟨15872, by decide⟩,⟨15873, by decide⟩,⟨15874, by decide⟩,⟨15875, by decide⟩,⟨15876, by decide⟩,⟨15877, by decide⟩,⟨15878, by decide⟩,⟨15879, by decide⟩,⟨15880, by decide⟩,⟨15881, by decide⟩,⟨15882, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15755 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15755 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_15755
