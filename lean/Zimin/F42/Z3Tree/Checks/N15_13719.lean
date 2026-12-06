import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13719`: IDs 13719 … 13846

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13719 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13719
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13719, by decide⟩,⟨13720, by decide⟩,⟨13721, by decide⟩,⟨13722, by decide⟩,⟨13723, by decide⟩,⟨13724, by decide⟩,⟨13725, by decide⟩,⟨13726, by decide⟩,⟨13727, by decide⟩,⟨13728, by decide⟩,⟨13729, by decide⟩,⟨13730, by decide⟩,⟨13731, by decide⟩,⟨13732, by decide⟩,⟨13733, by decide⟩,⟨13734, by decide⟩]
def part1 : List (Fin 77381) := [⟨13735, by decide⟩,⟨13736, by decide⟩,⟨13737, by decide⟩,⟨13738, by decide⟩,⟨13739, by decide⟩,⟨13740, by decide⟩,⟨13741, by decide⟩,⟨13742, by decide⟩,⟨13743, by decide⟩,⟨13744, by decide⟩,⟨13745, by decide⟩,⟨13746, by decide⟩,⟨13747, by decide⟩,⟨13748, by decide⟩,⟨13749, by decide⟩,⟨13750, by decide⟩]
def part2 : List (Fin 77381) := [⟨13751, by decide⟩,⟨13752, by decide⟩,⟨13753, by decide⟩,⟨13754, by decide⟩,⟨13755, by decide⟩,⟨13756, by decide⟩,⟨13757, by decide⟩,⟨13758, by decide⟩,⟨13759, by decide⟩,⟨13760, by decide⟩,⟨13761, by decide⟩,⟨13762, by decide⟩,⟨13763, by decide⟩,⟨13764, by decide⟩,⟨13765, by decide⟩,⟨13766, by decide⟩]
def part3 : List (Fin 77381) := [⟨13767, by decide⟩,⟨13768, by decide⟩,⟨13769, by decide⟩,⟨13770, by decide⟩,⟨13771, by decide⟩,⟨13772, by decide⟩,⟨13773, by decide⟩,⟨13774, by decide⟩,⟨13775, by decide⟩,⟨13776, by decide⟩,⟨13777, by decide⟩,⟨13778, by decide⟩,⟨13779, by decide⟩,⟨13780, by decide⟩,⟨13781, by decide⟩,⟨13782, by decide⟩]
def part4 : List (Fin 77381) := [⟨13783, by decide⟩,⟨13784, by decide⟩,⟨13785, by decide⟩,⟨13786, by decide⟩,⟨13787, by decide⟩,⟨13788, by decide⟩,⟨13789, by decide⟩,⟨13790, by decide⟩,⟨13791, by decide⟩,⟨13792, by decide⟩,⟨13793, by decide⟩,⟨13794, by decide⟩,⟨13795, by decide⟩,⟨13796, by decide⟩,⟨13797, by decide⟩,⟨13798, by decide⟩]
def part5 : List (Fin 77381) := [⟨13799, by decide⟩,⟨13800, by decide⟩,⟨13801, by decide⟩,⟨13802, by decide⟩,⟨13803, by decide⟩,⟨13804, by decide⟩,⟨13805, by decide⟩,⟨13806, by decide⟩,⟨13807, by decide⟩,⟨13808, by decide⟩,⟨13809, by decide⟩,⟨13810, by decide⟩,⟨13811, by decide⟩,⟨13812, by decide⟩,⟨13813, by decide⟩,⟨13814, by decide⟩]
def part6 : List (Fin 77381) := [⟨13815, by decide⟩,⟨13816, by decide⟩,⟨13817, by decide⟩,⟨13818, by decide⟩,⟨13819, by decide⟩,⟨13820, by decide⟩,⟨13821, by decide⟩,⟨13822, by decide⟩,⟨13823, by decide⟩,⟨13824, by decide⟩,⟨13825, by decide⟩,⟨13826, by decide⟩,⟨13827, by decide⟩,⟨13828, by decide⟩,⟨13829, by decide⟩,⟨13830, by decide⟩]
def part7 : List (Fin 77381) := [⟨13831, by decide⟩,⟨13832, by decide⟩,⟨13833, by decide⟩,⟨13834, by decide⟩,⟨13835, by decide⟩,⟨13836, by decide⟩,⟨13837, by decide⟩,⟨13838, by decide⟩,⟨13839, by decide⟩,⟨13840, by decide⟩,⟨13841, by decide⟩,⟨13842, by decide⟩,⟨13843, by decide⟩,⟨13844, by decide⟩,⟨13845, by decide⟩,⟨13846, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13719 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13719 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13719
