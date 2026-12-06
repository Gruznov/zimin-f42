import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12695`: IDs 12695 … 12822

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12695 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12695
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12695, by decide⟩,⟨12696, by decide⟩,⟨12697, by decide⟩,⟨12698, by decide⟩,⟨12699, by decide⟩,⟨12700, by decide⟩,⟨12701, by decide⟩,⟨12702, by decide⟩,⟨12703, by decide⟩,⟨12704, by decide⟩,⟨12705, by decide⟩,⟨12706, by decide⟩,⟨12707, by decide⟩,⟨12708, by decide⟩,⟨12709, by decide⟩,⟨12710, by decide⟩]
def part1 : List (Fin 77381) := [⟨12711, by decide⟩,⟨12712, by decide⟩,⟨12713, by decide⟩,⟨12714, by decide⟩,⟨12715, by decide⟩,⟨12716, by decide⟩,⟨12717, by decide⟩,⟨12718, by decide⟩,⟨12719, by decide⟩,⟨12720, by decide⟩,⟨12721, by decide⟩,⟨12722, by decide⟩,⟨12723, by decide⟩,⟨12724, by decide⟩,⟨12725, by decide⟩,⟨12726, by decide⟩]
def part2 : List (Fin 77381) := [⟨12727, by decide⟩,⟨12728, by decide⟩,⟨12729, by decide⟩,⟨12730, by decide⟩,⟨12731, by decide⟩,⟨12732, by decide⟩,⟨12733, by decide⟩,⟨12734, by decide⟩,⟨12735, by decide⟩,⟨12736, by decide⟩,⟨12737, by decide⟩,⟨12738, by decide⟩,⟨12739, by decide⟩,⟨12740, by decide⟩,⟨12741, by decide⟩,⟨12742, by decide⟩]
def part3 : List (Fin 77381) := [⟨12743, by decide⟩,⟨12744, by decide⟩,⟨12745, by decide⟩,⟨12746, by decide⟩,⟨12747, by decide⟩,⟨12748, by decide⟩,⟨12749, by decide⟩,⟨12750, by decide⟩,⟨12751, by decide⟩,⟨12752, by decide⟩,⟨12753, by decide⟩,⟨12754, by decide⟩,⟨12755, by decide⟩,⟨12756, by decide⟩,⟨12757, by decide⟩,⟨12758, by decide⟩]
def part4 : List (Fin 77381) := [⟨12759, by decide⟩,⟨12760, by decide⟩,⟨12761, by decide⟩,⟨12762, by decide⟩,⟨12763, by decide⟩,⟨12764, by decide⟩,⟨12765, by decide⟩,⟨12766, by decide⟩,⟨12767, by decide⟩,⟨12768, by decide⟩,⟨12769, by decide⟩,⟨12770, by decide⟩,⟨12771, by decide⟩,⟨12772, by decide⟩,⟨12773, by decide⟩,⟨12774, by decide⟩]
def part5 : List (Fin 77381) := [⟨12775, by decide⟩,⟨12776, by decide⟩,⟨12777, by decide⟩,⟨12778, by decide⟩,⟨12779, by decide⟩,⟨12780, by decide⟩,⟨12781, by decide⟩,⟨12782, by decide⟩,⟨12783, by decide⟩,⟨12784, by decide⟩,⟨12785, by decide⟩,⟨12786, by decide⟩,⟨12787, by decide⟩,⟨12788, by decide⟩,⟨12789, by decide⟩,⟨12790, by decide⟩]
def part6 : List (Fin 77381) := [⟨12791, by decide⟩,⟨12792, by decide⟩,⟨12793, by decide⟩,⟨12794, by decide⟩,⟨12795, by decide⟩,⟨12796, by decide⟩,⟨12797, by decide⟩,⟨12798, by decide⟩,⟨12799, by decide⟩,⟨12800, by decide⟩,⟨12801, by decide⟩,⟨12802, by decide⟩,⟨12803, by decide⟩,⟨12804, by decide⟩,⟨12805, by decide⟩,⟨12806, by decide⟩]
def part7 : List (Fin 77381) := [⟨12807, by decide⟩,⟨12808, by decide⟩,⟨12809, by decide⟩,⟨12810, by decide⟩,⟨12811, by decide⟩,⟨12812, by decide⟩,⟨12813, by decide⟩,⟨12814, by decide⟩,⟨12815, by decide⟩,⟨12816, by decide⟩,⟨12817, by decide⟩,⟨12818, by decide⟩,⟨12819, by decide⟩,⟨12820, by decide⟩,⟨12821, by decide⟩,⟨12822, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12695 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12695 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12695
