import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34657`: IDs 34657 … 34784

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34657 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34657
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34657, by decide⟩,⟨34658, by decide⟩,⟨34659, by decide⟩,⟨34660, by decide⟩,⟨34661, by decide⟩,⟨34662, by decide⟩,⟨34663, by decide⟩,⟨34664, by decide⟩,⟨34665, by decide⟩,⟨34666, by decide⟩,⟨34667, by decide⟩,⟨34668, by decide⟩,⟨34669, by decide⟩,⟨34670, by decide⟩,⟨34671, by decide⟩,⟨34672, by decide⟩]
def part1 : List (Fin 77381) := [⟨34673, by decide⟩,⟨34674, by decide⟩,⟨34675, by decide⟩,⟨34676, by decide⟩,⟨34677, by decide⟩,⟨34678, by decide⟩,⟨34679, by decide⟩,⟨34680, by decide⟩,⟨34681, by decide⟩,⟨34682, by decide⟩,⟨34683, by decide⟩,⟨34684, by decide⟩,⟨34685, by decide⟩,⟨34686, by decide⟩,⟨34687, by decide⟩,⟨34688, by decide⟩]
def part2 : List (Fin 77381) := [⟨34689, by decide⟩,⟨34690, by decide⟩,⟨34691, by decide⟩,⟨34692, by decide⟩,⟨34693, by decide⟩,⟨34694, by decide⟩,⟨34695, by decide⟩,⟨34696, by decide⟩,⟨34697, by decide⟩,⟨34698, by decide⟩,⟨34699, by decide⟩,⟨34700, by decide⟩,⟨34701, by decide⟩,⟨34702, by decide⟩,⟨34703, by decide⟩,⟨34704, by decide⟩]
def part3 : List (Fin 77381) := [⟨34705, by decide⟩,⟨34706, by decide⟩,⟨34707, by decide⟩,⟨34708, by decide⟩,⟨34709, by decide⟩,⟨34710, by decide⟩,⟨34711, by decide⟩,⟨34712, by decide⟩,⟨34713, by decide⟩,⟨34714, by decide⟩,⟨34715, by decide⟩,⟨34716, by decide⟩,⟨34717, by decide⟩,⟨34718, by decide⟩,⟨34719, by decide⟩,⟨34720, by decide⟩]
def part4 : List (Fin 77381) := [⟨34721, by decide⟩,⟨34722, by decide⟩,⟨34723, by decide⟩,⟨34724, by decide⟩,⟨34725, by decide⟩,⟨34726, by decide⟩,⟨34727, by decide⟩,⟨34728, by decide⟩,⟨34729, by decide⟩,⟨34730, by decide⟩,⟨34731, by decide⟩,⟨34732, by decide⟩,⟨34733, by decide⟩,⟨34734, by decide⟩,⟨34735, by decide⟩,⟨34736, by decide⟩]
def part5 : List (Fin 77381) := [⟨34737, by decide⟩,⟨34738, by decide⟩,⟨34739, by decide⟩,⟨34740, by decide⟩,⟨34741, by decide⟩,⟨34742, by decide⟩,⟨34743, by decide⟩,⟨34744, by decide⟩,⟨34745, by decide⟩,⟨34746, by decide⟩,⟨34747, by decide⟩,⟨34748, by decide⟩,⟨34749, by decide⟩,⟨34750, by decide⟩,⟨34751, by decide⟩,⟨34752, by decide⟩]
def part6 : List (Fin 77381) := [⟨34753, by decide⟩,⟨34754, by decide⟩,⟨34755, by decide⟩,⟨34756, by decide⟩,⟨34757, by decide⟩,⟨34758, by decide⟩,⟨34759, by decide⟩,⟨34760, by decide⟩,⟨34761, by decide⟩,⟨34762, by decide⟩,⟨34763, by decide⟩,⟨34764, by decide⟩,⟨34765, by decide⟩,⟨34766, by decide⟩,⟨34767, by decide⟩,⟨34768, by decide⟩]
def part7 : List (Fin 77381) := [⟨34769, by decide⟩,⟨34770, by decide⟩,⟨34771, by decide⟩,⟨34772, by decide⟩,⟨34773, by decide⟩,⟨34774, by decide⟩,⟨34775, by decide⟩,⟨34776, by decide⟩,⟨34777, by decide⟩,⟨34778, by decide⟩,⟨34779, by decide⟩,⟨34780, by decide⟩,⟨34781, by decide⟩,⟨34782, by decide⟩,⟨34783, by decide⟩,⟨34784, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34657 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34657 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34657
