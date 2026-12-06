import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59675`: IDs 59675 … 59802

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59675 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59675
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59675, by decide⟩,⟨59676, by decide⟩,⟨59677, by decide⟩,⟨59678, by decide⟩,⟨59679, by decide⟩,⟨59680, by decide⟩,⟨59681, by decide⟩,⟨59682, by decide⟩,⟨59683, by decide⟩,⟨59684, by decide⟩,⟨59685, by decide⟩,⟨59686, by decide⟩,⟨59687, by decide⟩,⟨59688, by decide⟩,⟨59689, by decide⟩,⟨59690, by decide⟩]
def part1 : List (Fin 77381) := [⟨59691, by decide⟩,⟨59692, by decide⟩,⟨59693, by decide⟩,⟨59694, by decide⟩,⟨59695, by decide⟩,⟨59696, by decide⟩,⟨59697, by decide⟩,⟨59698, by decide⟩,⟨59699, by decide⟩,⟨59700, by decide⟩,⟨59701, by decide⟩,⟨59702, by decide⟩,⟨59703, by decide⟩,⟨59704, by decide⟩,⟨59705, by decide⟩,⟨59706, by decide⟩]
def part2 : List (Fin 77381) := [⟨59707, by decide⟩,⟨59708, by decide⟩,⟨59709, by decide⟩,⟨59710, by decide⟩,⟨59711, by decide⟩,⟨59712, by decide⟩,⟨59713, by decide⟩,⟨59714, by decide⟩,⟨59715, by decide⟩,⟨59716, by decide⟩,⟨59717, by decide⟩,⟨59718, by decide⟩,⟨59719, by decide⟩,⟨59720, by decide⟩,⟨59721, by decide⟩,⟨59722, by decide⟩]
def part3 : List (Fin 77381) := [⟨59723, by decide⟩,⟨59724, by decide⟩,⟨59725, by decide⟩,⟨59726, by decide⟩,⟨59727, by decide⟩,⟨59728, by decide⟩,⟨59729, by decide⟩,⟨59730, by decide⟩,⟨59731, by decide⟩,⟨59732, by decide⟩,⟨59733, by decide⟩,⟨59734, by decide⟩,⟨59735, by decide⟩,⟨59736, by decide⟩,⟨59737, by decide⟩,⟨59738, by decide⟩]
def part4 : List (Fin 77381) := [⟨59739, by decide⟩,⟨59740, by decide⟩,⟨59741, by decide⟩,⟨59742, by decide⟩,⟨59743, by decide⟩,⟨59744, by decide⟩,⟨59745, by decide⟩,⟨59746, by decide⟩,⟨59747, by decide⟩,⟨59748, by decide⟩,⟨59749, by decide⟩,⟨59750, by decide⟩,⟨59751, by decide⟩,⟨59752, by decide⟩,⟨59753, by decide⟩,⟨59754, by decide⟩]
def part5 : List (Fin 77381) := [⟨59755, by decide⟩,⟨59756, by decide⟩,⟨59757, by decide⟩,⟨59758, by decide⟩,⟨59759, by decide⟩,⟨59760, by decide⟩,⟨59761, by decide⟩,⟨59762, by decide⟩,⟨59763, by decide⟩,⟨59764, by decide⟩,⟨59765, by decide⟩,⟨59766, by decide⟩,⟨59767, by decide⟩,⟨59768, by decide⟩,⟨59769, by decide⟩,⟨59770, by decide⟩]
def part6 : List (Fin 77381) := [⟨59771, by decide⟩,⟨59772, by decide⟩,⟨59773, by decide⟩,⟨59774, by decide⟩,⟨59775, by decide⟩,⟨59776, by decide⟩,⟨59777, by decide⟩,⟨59778, by decide⟩,⟨59779, by decide⟩,⟨59780, by decide⟩,⟨59781, by decide⟩,⟨59782, by decide⟩,⟨59783, by decide⟩,⟨59784, by decide⟩,⟨59785, by decide⟩,⟨59786, by decide⟩]
def part7 : List (Fin 77381) := [⟨59787, by decide⟩,⟨59788, by decide⟩,⟨59789, by decide⟩,⟨59790, by decide⟩,⟨59791, by decide⟩,⟨59792, by decide⟩,⟨59793, by decide⟩,⟨59794, by decide⟩,⟨59795, by decide⟩,⟨59796, by decide⟩,⟨59797, by decide⟩,⟨59798, by decide⟩,⟨59799, by decide⟩,⟨59800, by decide⟩,⟨59801, by decide⟩,⟨59802, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59675 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59675 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59675
