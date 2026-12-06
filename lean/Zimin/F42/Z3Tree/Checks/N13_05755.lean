import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05755`: IDs 5755 … 5882

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5755 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05755
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5755, by decide⟩,⟨5756, by decide⟩,⟨5757, by decide⟩,⟨5758, by decide⟩,⟨5759, by decide⟩,⟨5760, by decide⟩,⟨5761, by decide⟩,⟨5762, by decide⟩,⟨5763, by decide⟩,⟨5764, by decide⟩,⟨5765, by decide⟩,⟨5766, by decide⟩,⟨5767, by decide⟩,⟨5768, by decide⟩,⟨5769, by decide⟩,⟨5770, by decide⟩]
def part1 : List (Fin 77381) := [⟨5771, by decide⟩,⟨5772, by decide⟩,⟨5773, by decide⟩,⟨5774, by decide⟩,⟨5775, by decide⟩,⟨5776, by decide⟩,⟨5777, by decide⟩,⟨5778, by decide⟩,⟨5779, by decide⟩,⟨5780, by decide⟩,⟨5781, by decide⟩,⟨5782, by decide⟩,⟨5783, by decide⟩,⟨5784, by decide⟩,⟨5785, by decide⟩,⟨5786, by decide⟩]
def part2 : List (Fin 77381) := [⟨5787, by decide⟩,⟨5788, by decide⟩,⟨5789, by decide⟩,⟨5790, by decide⟩,⟨5791, by decide⟩,⟨5792, by decide⟩,⟨5793, by decide⟩,⟨5794, by decide⟩,⟨5795, by decide⟩,⟨5796, by decide⟩,⟨5797, by decide⟩,⟨5798, by decide⟩,⟨5799, by decide⟩,⟨5800, by decide⟩,⟨5801, by decide⟩,⟨5802, by decide⟩]
def part3 : List (Fin 77381) := [⟨5803, by decide⟩,⟨5804, by decide⟩,⟨5805, by decide⟩,⟨5806, by decide⟩,⟨5807, by decide⟩,⟨5808, by decide⟩,⟨5809, by decide⟩,⟨5810, by decide⟩,⟨5811, by decide⟩,⟨5812, by decide⟩,⟨5813, by decide⟩,⟨5814, by decide⟩,⟨5815, by decide⟩,⟨5816, by decide⟩,⟨5817, by decide⟩,⟨5818, by decide⟩]
def part4 : List (Fin 77381) := [⟨5819, by decide⟩,⟨5820, by decide⟩,⟨5821, by decide⟩,⟨5822, by decide⟩,⟨5823, by decide⟩,⟨5824, by decide⟩,⟨5825, by decide⟩,⟨5826, by decide⟩,⟨5827, by decide⟩,⟨5828, by decide⟩,⟨5829, by decide⟩,⟨5830, by decide⟩,⟨5831, by decide⟩,⟨5832, by decide⟩,⟨5833, by decide⟩,⟨5834, by decide⟩]
def part5 : List (Fin 77381) := [⟨5835, by decide⟩,⟨5836, by decide⟩,⟨5837, by decide⟩,⟨5838, by decide⟩,⟨5839, by decide⟩,⟨5840, by decide⟩,⟨5841, by decide⟩,⟨5842, by decide⟩,⟨5843, by decide⟩,⟨5844, by decide⟩,⟨5845, by decide⟩,⟨5846, by decide⟩,⟨5847, by decide⟩,⟨5848, by decide⟩,⟨5849, by decide⟩,⟨5850, by decide⟩]
def part6 : List (Fin 77381) := [⟨5851, by decide⟩,⟨5852, by decide⟩,⟨5853, by decide⟩,⟨5854, by decide⟩,⟨5855, by decide⟩,⟨5856, by decide⟩,⟨5857, by decide⟩,⟨5858, by decide⟩,⟨5859, by decide⟩,⟨5860, by decide⟩,⟨5861, by decide⟩,⟨5862, by decide⟩,⟨5863, by decide⟩,⟨5864, by decide⟩,⟨5865, by decide⟩,⟨5866, by decide⟩]
def part7 : List (Fin 77381) := [⟨5867, by decide⟩,⟨5868, by decide⟩,⟨5869, by decide⟩,⟨5870, by decide⟩,⟨5871, by decide⟩,⟨5872, by decide⟩,⟨5873, by decide⟩,⟨5874, by decide⟩,⟨5875, by decide⟩,⟨5876, by decide⟩,⟨5877, by decide⟩,⟨5878, by decide⟩,⟨5879, by decide⟩,⟨5880, by decide⟩,⟨5881, by decide⟩,⟨5882, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5755 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5755 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05755
