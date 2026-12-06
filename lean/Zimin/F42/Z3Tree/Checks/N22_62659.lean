import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_62659`: IDs 62659 … 62786

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62659 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_62659
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62659, by decide⟩,⟨62660, by decide⟩,⟨62661, by decide⟩,⟨62662, by decide⟩,⟨62663, by decide⟩,⟨62664, by decide⟩,⟨62665, by decide⟩,⟨62666, by decide⟩,⟨62667, by decide⟩,⟨62668, by decide⟩,⟨62669, by decide⟩,⟨62670, by decide⟩,⟨62671, by decide⟩,⟨62672, by decide⟩,⟨62673, by decide⟩,⟨62674, by decide⟩]
def part1 : List (Fin 77381) := [⟨62675, by decide⟩,⟨62676, by decide⟩,⟨62677, by decide⟩,⟨62678, by decide⟩,⟨62679, by decide⟩,⟨62680, by decide⟩,⟨62681, by decide⟩,⟨62682, by decide⟩,⟨62683, by decide⟩,⟨62684, by decide⟩,⟨62685, by decide⟩,⟨62686, by decide⟩,⟨62687, by decide⟩,⟨62688, by decide⟩,⟨62689, by decide⟩,⟨62690, by decide⟩]
def part2 : List (Fin 77381) := [⟨62691, by decide⟩,⟨62692, by decide⟩,⟨62693, by decide⟩,⟨62694, by decide⟩,⟨62695, by decide⟩,⟨62696, by decide⟩,⟨62697, by decide⟩,⟨62698, by decide⟩,⟨62699, by decide⟩,⟨62700, by decide⟩,⟨62701, by decide⟩,⟨62702, by decide⟩,⟨62703, by decide⟩,⟨62704, by decide⟩,⟨62705, by decide⟩,⟨62706, by decide⟩]
def part3 : List (Fin 77381) := [⟨62707, by decide⟩,⟨62708, by decide⟩,⟨62709, by decide⟩,⟨62710, by decide⟩,⟨62711, by decide⟩,⟨62712, by decide⟩,⟨62713, by decide⟩,⟨62714, by decide⟩,⟨62715, by decide⟩,⟨62716, by decide⟩,⟨62717, by decide⟩,⟨62718, by decide⟩,⟨62719, by decide⟩,⟨62720, by decide⟩,⟨62721, by decide⟩,⟨62722, by decide⟩]
def part4 : List (Fin 77381) := [⟨62723, by decide⟩,⟨62724, by decide⟩,⟨62725, by decide⟩,⟨62726, by decide⟩,⟨62727, by decide⟩,⟨62728, by decide⟩,⟨62729, by decide⟩,⟨62730, by decide⟩,⟨62731, by decide⟩,⟨62732, by decide⟩,⟨62733, by decide⟩,⟨62734, by decide⟩,⟨62735, by decide⟩,⟨62736, by decide⟩,⟨62737, by decide⟩,⟨62738, by decide⟩]
def part5 : List (Fin 77381) := [⟨62739, by decide⟩,⟨62740, by decide⟩,⟨62741, by decide⟩,⟨62742, by decide⟩,⟨62743, by decide⟩,⟨62744, by decide⟩,⟨62745, by decide⟩,⟨62746, by decide⟩,⟨62747, by decide⟩,⟨62748, by decide⟩,⟨62749, by decide⟩,⟨62750, by decide⟩,⟨62751, by decide⟩,⟨62752, by decide⟩,⟨62753, by decide⟩,⟨62754, by decide⟩]
def part6 : List (Fin 77381) := [⟨62755, by decide⟩,⟨62756, by decide⟩,⟨62757, by decide⟩,⟨62758, by decide⟩,⟨62759, by decide⟩,⟨62760, by decide⟩,⟨62761, by decide⟩,⟨62762, by decide⟩,⟨62763, by decide⟩,⟨62764, by decide⟩,⟨62765, by decide⟩,⟨62766, by decide⟩,⟨62767, by decide⟩,⟨62768, by decide⟩,⟨62769, by decide⟩,⟨62770, by decide⟩]
def part7 : List (Fin 77381) := [⟨62771, by decide⟩,⟨62772, by decide⟩,⟨62773, by decide⟩,⟨62774, by decide⟩,⟨62775, by decide⟩,⟨62776, by decide⟩,⟨62777, by decide⟩,⟨62778, by decide⟩,⟨62779, by decide⟩,⟨62780, by decide⟩,⟨62781, by decide⟩,⟨62782, by decide⟩,⟨62783, by decide⟩,⟨62784, by decide⟩,⟨62785, by decide⟩,⟨62786, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62659 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62659 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_62659
