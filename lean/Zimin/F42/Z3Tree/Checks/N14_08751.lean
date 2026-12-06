import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08751`: IDs 8751 … 8878

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8751 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08751
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8751, by decide⟩,⟨8752, by decide⟩,⟨8753, by decide⟩,⟨8754, by decide⟩,⟨8755, by decide⟩,⟨8756, by decide⟩,⟨8757, by decide⟩,⟨8758, by decide⟩,⟨8759, by decide⟩,⟨8760, by decide⟩,⟨8761, by decide⟩,⟨8762, by decide⟩,⟨8763, by decide⟩,⟨8764, by decide⟩,⟨8765, by decide⟩,⟨8766, by decide⟩]
def part1 : List (Fin 77381) := [⟨8767, by decide⟩,⟨8768, by decide⟩,⟨8769, by decide⟩,⟨8770, by decide⟩,⟨8771, by decide⟩,⟨8772, by decide⟩,⟨8773, by decide⟩,⟨8774, by decide⟩,⟨8775, by decide⟩,⟨8776, by decide⟩,⟨8777, by decide⟩,⟨8778, by decide⟩,⟨8779, by decide⟩,⟨8780, by decide⟩,⟨8781, by decide⟩,⟨8782, by decide⟩]
def part2 : List (Fin 77381) := [⟨8783, by decide⟩,⟨8784, by decide⟩,⟨8785, by decide⟩,⟨8786, by decide⟩,⟨8787, by decide⟩,⟨8788, by decide⟩,⟨8789, by decide⟩,⟨8790, by decide⟩,⟨8791, by decide⟩,⟨8792, by decide⟩,⟨8793, by decide⟩,⟨8794, by decide⟩,⟨8795, by decide⟩,⟨8796, by decide⟩,⟨8797, by decide⟩,⟨8798, by decide⟩]
def part3 : List (Fin 77381) := [⟨8799, by decide⟩,⟨8800, by decide⟩,⟨8801, by decide⟩,⟨8802, by decide⟩,⟨8803, by decide⟩,⟨8804, by decide⟩,⟨8805, by decide⟩,⟨8806, by decide⟩,⟨8807, by decide⟩,⟨8808, by decide⟩,⟨8809, by decide⟩,⟨8810, by decide⟩,⟨8811, by decide⟩,⟨8812, by decide⟩,⟨8813, by decide⟩,⟨8814, by decide⟩]
def part4 : List (Fin 77381) := [⟨8815, by decide⟩,⟨8816, by decide⟩,⟨8817, by decide⟩,⟨8818, by decide⟩,⟨8819, by decide⟩,⟨8820, by decide⟩,⟨8821, by decide⟩,⟨8822, by decide⟩,⟨8823, by decide⟩,⟨8824, by decide⟩,⟨8825, by decide⟩,⟨8826, by decide⟩,⟨8827, by decide⟩,⟨8828, by decide⟩,⟨8829, by decide⟩,⟨8830, by decide⟩]
def part5 : List (Fin 77381) := [⟨8831, by decide⟩,⟨8832, by decide⟩,⟨8833, by decide⟩,⟨8834, by decide⟩,⟨8835, by decide⟩,⟨8836, by decide⟩,⟨8837, by decide⟩,⟨8838, by decide⟩,⟨8839, by decide⟩,⟨8840, by decide⟩,⟨8841, by decide⟩,⟨8842, by decide⟩,⟨8843, by decide⟩,⟨8844, by decide⟩,⟨8845, by decide⟩,⟨8846, by decide⟩]
def part6 : List (Fin 77381) := [⟨8847, by decide⟩,⟨8848, by decide⟩,⟨8849, by decide⟩,⟨8850, by decide⟩,⟨8851, by decide⟩,⟨8852, by decide⟩,⟨8853, by decide⟩,⟨8854, by decide⟩,⟨8855, by decide⟩,⟨8856, by decide⟩,⟨8857, by decide⟩,⟨8858, by decide⟩,⟨8859, by decide⟩,⟨8860, by decide⟩,⟨8861, by decide⟩,⟨8862, by decide⟩]
def part7 : List (Fin 77381) := [⟨8863, by decide⟩,⟨8864, by decide⟩,⟨8865, by decide⟩,⟨8866, by decide⟩,⟨8867, by decide⟩,⟨8868, by decide⟩,⟨8869, by decide⟩,⟨8870, by decide⟩,⟨8871, by decide⟩,⟨8872, by decide⟩,⟨8873, by decide⟩,⟨8874, by decide⟩,⟨8875, by decide⟩,⟨8876, by decide⟩,⟨8877, by decide⟩,⟨8878, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8751 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8751 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08751
