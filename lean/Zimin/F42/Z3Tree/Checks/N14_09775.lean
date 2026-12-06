import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09775`: IDs 9775 … 9902

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9775 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09775
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9775, by decide⟩,⟨9776, by decide⟩,⟨9777, by decide⟩,⟨9778, by decide⟩,⟨9779, by decide⟩,⟨9780, by decide⟩,⟨9781, by decide⟩,⟨9782, by decide⟩,⟨9783, by decide⟩,⟨9784, by decide⟩,⟨9785, by decide⟩,⟨9786, by decide⟩,⟨9787, by decide⟩,⟨9788, by decide⟩,⟨9789, by decide⟩,⟨9790, by decide⟩]
def part1 : List (Fin 77381) := [⟨9791, by decide⟩,⟨9792, by decide⟩,⟨9793, by decide⟩,⟨9794, by decide⟩,⟨9795, by decide⟩,⟨9796, by decide⟩,⟨9797, by decide⟩,⟨9798, by decide⟩,⟨9799, by decide⟩,⟨9800, by decide⟩,⟨9801, by decide⟩,⟨9802, by decide⟩,⟨9803, by decide⟩,⟨9804, by decide⟩,⟨9805, by decide⟩,⟨9806, by decide⟩]
def part2 : List (Fin 77381) := [⟨9807, by decide⟩,⟨9808, by decide⟩,⟨9809, by decide⟩,⟨9810, by decide⟩,⟨9811, by decide⟩,⟨9812, by decide⟩,⟨9813, by decide⟩,⟨9814, by decide⟩,⟨9815, by decide⟩,⟨9816, by decide⟩,⟨9817, by decide⟩,⟨9818, by decide⟩,⟨9819, by decide⟩,⟨9820, by decide⟩,⟨9821, by decide⟩,⟨9822, by decide⟩]
def part3 : List (Fin 77381) := [⟨9823, by decide⟩,⟨9824, by decide⟩,⟨9825, by decide⟩,⟨9826, by decide⟩,⟨9827, by decide⟩,⟨9828, by decide⟩,⟨9829, by decide⟩,⟨9830, by decide⟩,⟨9831, by decide⟩,⟨9832, by decide⟩,⟨9833, by decide⟩,⟨9834, by decide⟩,⟨9835, by decide⟩,⟨9836, by decide⟩,⟨9837, by decide⟩,⟨9838, by decide⟩]
def part4 : List (Fin 77381) := [⟨9839, by decide⟩,⟨9840, by decide⟩,⟨9841, by decide⟩,⟨9842, by decide⟩,⟨9843, by decide⟩,⟨9844, by decide⟩,⟨9845, by decide⟩,⟨9846, by decide⟩,⟨9847, by decide⟩,⟨9848, by decide⟩,⟨9849, by decide⟩,⟨9850, by decide⟩,⟨9851, by decide⟩,⟨9852, by decide⟩,⟨9853, by decide⟩,⟨9854, by decide⟩]
def part5 : List (Fin 77381) := [⟨9855, by decide⟩,⟨9856, by decide⟩,⟨9857, by decide⟩,⟨9858, by decide⟩,⟨9859, by decide⟩,⟨9860, by decide⟩,⟨9861, by decide⟩,⟨9862, by decide⟩,⟨9863, by decide⟩,⟨9864, by decide⟩,⟨9865, by decide⟩,⟨9866, by decide⟩,⟨9867, by decide⟩,⟨9868, by decide⟩,⟨9869, by decide⟩,⟨9870, by decide⟩]
def part6 : List (Fin 77381) := [⟨9871, by decide⟩,⟨9872, by decide⟩,⟨9873, by decide⟩,⟨9874, by decide⟩,⟨9875, by decide⟩,⟨9876, by decide⟩,⟨9877, by decide⟩,⟨9878, by decide⟩,⟨9879, by decide⟩,⟨9880, by decide⟩,⟨9881, by decide⟩,⟨9882, by decide⟩,⟨9883, by decide⟩,⟨9884, by decide⟩,⟨9885, by decide⟩,⟨9886, by decide⟩]
def part7 : List (Fin 77381) := [⟨9887, by decide⟩,⟨9888, by decide⟩,⟨9889, by decide⟩,⟨9890, by decide⟩,⟨9891, by decide⟩,⟨9892, by decide⟩,⟨9893, by decide⟩,⟨9894, by decide⟩,⟨9895, by decide⟩,⟨9896, by decide⟩,⟨9897, by decide⟩,⟨9898, by decide⟩,⟨9899, by decide⟩,⟨9900, by decide⟩,⟨9901, by decide⟩,⟨9902, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9775 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9775 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09775
