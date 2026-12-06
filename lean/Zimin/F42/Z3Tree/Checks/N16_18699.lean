import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18699`: IDs 18699 … 18826

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18699 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18699
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18699, by decide⟩,⟨18700, by decide⟩,⟨18701, by decide⟩,⟨18702, by decide⟩,⟨18703, by decide⟩,⟨18704, by decide⟩,⟨18705, by decide⟩,⟨18706, by decide⟩,⟨18707, by decide⟩,⟨18708, by decide⟩,⟨18709, by decide⟩,⟨18710, by decide⟩,⟨18711, by decide⟩,⟨18712, by decide⟩,⟨18713, by decide⟩,⟨18714, by decide⟩]
def part1 : List (Fin 77381) := [⟨18715, by decide⟩,⟨18716, by decide⟩,⟨18717, by decide⟩,⟨18718, by decide⟩,⟨18719, by decide⟩,⟨18720, by decide⟩,⟨18721, by decide⟩,⟨18722, by decide⟩,⟨18723, by decide⟩,⟨18724, by decide⟩,⟨18725, by decide⟩,⟨18726, by decide⟩,⟨18727, by decide⟩,⟨18728, by decide⟩,⟨18729, by decide⟩,⟨18730, by decide⟩]
def part2 : List (Fin 77381) := [⟨18731, by decide⟩,⟨18732, by decide⟩,⟨18733, by decide⟩,⟨18734, by decide⟩,⟨18735, by decide⟩,⟨18736, by decide⟩,⟨18737, by decide⟩,⟨18738, by decide⟩,⟨18739, by decide⟩,⟨18740, by decide⟩,⟨18741, by decide⟩,⟨18742, by decide⟩,⟨18743, by decide⟩,⟨18744, by decide⟩,⟨18745, by decide⟩,⟨18746, by decide⟩]
def part3 : List (Fin 77381) := [⟨18747, by decide⟩,⟨18748, by decide⟩,⟨18749, by decide⟩,⟨18750, by decide⟩,⟨18751, by decide⟩,⟨18752, by decide⟩,⟨18753, by decide⟩,⟨18754, by decide⟩,⟨18755, by decide⟩,⟨18756, by decide⟩,⟨18757, by decide⟩,⟨18758, by decide⟩,⟨18759, by decide⟩,⟨18760, by decide⟩,⟨18761, by decide⟩,⟨18762, by decide⟩]
def part4 : List (Fin 77381) := [⟨18763, by decide⟩,⟨18764, by decide⟩,⟨18765, by decide⟩,⟨18766, by decide⟩,⟨18767, by decide⟩,⟨18768, by decide⟩,⟨18769, by decide⟩,⟨18770, by decide⟩,⟨18771, by decide⟩,⟨18772, by decide⟩,⟨18773, by decide⟩,⟨18774, by decide⟩,⟨18775, by decide⟩,⟨18776, by decide⟩,⟨18777, by decide⟩,⟨18778, by decide⟩]
def part5 : List (Fin 77381) := [⟨18779, by decide⟩,⟨18780, by decide⟩,⟨18781, by decide⟩,⟨18782, by decide⟩,⟨18783, by decide⟩,⟨18784, by decide⟩,⟨18785, by decide⟩,⟨18786, by decide⟩,⟨18787, by decide⟩,⟨18788, by decide⟩,⟨18789, by decide⟩,⟨18790, by decide⟩,⟨18791, by decide⟩,⟨18792, by decide⟩,⟨18793, by decide⟩,⟨18794, by decide⟩]
def part6 : List (Fin 77381) := [⟨18795, by decide⟩,⟨18796, by decide⟩,⟨18797, by decide⟩,⟨18798, by decide⟩,⟨18799, by decide⟩,⟨18800, by decide⟩,⟨18801, by decide⟩,⟨18802, by decide⟩,⟨18803, by decide⟩,⟨18804, by decide⟩,⟨18805, by decide⟩,⟨18806, by decide⟩,⟨18807, by decide⟩,⟨18808, by decide⟩,⟨18809, by decide⟩,⟨18810, by decide⟩]
def part7 : List (Fin 77381) := [⟨18811, by decide⟩,⟨18812, by decide⟩,⟨18813, by decide⟩,⟨18814, by decide⟩,⟨18815, by decide⟩,⟨18816, by decide⟩,⟨18817, by decide⟩,⟨18818, by decide⟩,⟨18819, by decide⟩,⟨18820, by decide⟩,⟨18821, by decide⟩,⟨18822, by decide⟩,⟨18823, by decide⟩,⟨18824, by decide⟩,⟨18825, by decide⟩,⟨18826, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18699 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18699 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18699
