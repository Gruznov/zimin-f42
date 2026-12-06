import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73671`: IDs 73671 … 73798

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73671 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73671
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73671, by decide⟩,⟨73672, by decide⟩,⟨73673, by decide⟩,⟨73674, by decide⟩,⟨73675, by decide⟩,⟨73676, by decide⟩,⟨73677, by decide⟩,⟨73678, by decide⟩,⟨73679, by decide⟩,⟨73680, by decide⟩,⟨73681, by decide⟩,⟨73682, by decide⟩,⟨73683, by decide⟩,⟨73684, by decide⟩,⟨73685, by decide⟩,⟨73686, by decide⟩]
def part1 : List (Fin 77381) := [⟨73687, by decide⟩,⟨73688, by decide⟩,⟨73689, by decide⟩,⟨73690, by decide⟩,⟨73691, by decide⟩,⟨73692, by decide⟩,⟨73693, by decide⟩,⟨73694, by decide⟩,⟨73695, by decide⟩,⟨73696, by decide⟩,⟨73697, by decide⟩,⟨73698, by decide⟩,⟨73699, by decide⟩,⟨73700, by decide⟩,⟨73701, by decide⟩,⟨73702, by decide⟩]
def part2 : List (Fin 77381) := [⟨73703, by decide⟩,⟨73704, by decide⟩,⟨73705, by decide⟩,⟨73706, by decide⟩,⟨73707, by decide⟩,⟨73708, by decide⟩,⟨73709, by decide⟩,⟨73710, by decide⟩,⟨73711, by decide⟩,⟨73712, by decide⟩,⟨73713, by decide⟩,⟨73714, by decide⟩,⟨73715, by decide⟩,⟨73716, by decide⟩,⟨73717, by decide⟩,⟨73718, by decide⟩]
def part3 : List (Fin 77381) := [⟨73719, by decide⟩,⟨73720, by decide⟩,⟨73721, by decide⟩,⟨73722, by decide⟩,⟨73723, by decide⟩,⟨73724, by decide⟩,⟨73725, by decide⟩,⟨73726, by decide⟩,⟨73727, by decide⟩,⟨73728, by decide⟩,⟨73729, by decide⟩,⟨73730, by decide⟩,⟨73731, by decide⟩,⟨73732, by decide⟩,⟨73733, by decide⟩,⟨73734, by decide⟩]
def part4 : List (Fin 77381) := [⟨73735, by decide⟩,⟨73736, by decide⟩,⟨73737, by decide⟩,⟨73738, by decide⟩,⟨73739, by decide⟩,⟨73740, by decide⟩,⟨73741, by decide⟩,⟨73742, by decide⟩,⟨73743, by decide⟩,⟨73744, by decide⟩,⟨73745, by decide⟩,⟨73746, by decide⟩,⟨73747, by decide⟩,⟨73748, by decide⟩,⟨73749, by decide⟩,⟨73750, by decide⟩]
def part5 : List (Fin 77381) := [⟨73751, by decide⟩,⟨73752, by decide⟩,⟨73753, by decide⟩,⟨73754, by decide⟩,⟨73755, by decide⟩,⟨73756, by decide⟩,⟨73757, by decide⟩,⟨73758, by decide⟩,⟨73759, by decide⟩,⟨73760, by decide⟩,⟨73761, by decide⟩,⟨73762, by decide⟩,⟨73763, by decide⟩,⟨73764, by decide⟩,⟨73765, by decide⟩,⟨73766, by decide⟩]
def part6 : List (Fin 77381) := [⟨73767, by decide⟩,⟨73768, by decide⟩,⟨73769, by decide⟩,⟨73770, by decide⟩,⟨73771, by decide⟩,⟨73772, by decide⟩,⟨73773, by decide⟩,⟨73774, by decide⟩,⟨73775, by decide⟩,⟨73776, by decide⟩,⟨73777, by decide⟩,⟨73778, by decide⟩,⟨73779, by decide⟩,⟨73780, by decide⟩,⟨73781, by decide⟩,⟨73782, by decide⟩]
def part7 : List (Fin 77381) := [⟨73783, by decide⟩,⟨73784, by decide⟩,⟨73785, by decide⟩,⟨73786, by decide⟩,⟨73787, by decide⟩,⟨73788, by decide⟩,⟨73789, by decide⟩,⟨73790, by decide⟩,⟨73791, by decide⟩,⟨73792, by decide⟩,⟨73793, by decide⟩,⟨73794, by decide⟩,⟨73795, by decide⟩,⟨73796, by decide⟩,⟨73797, by decide⟩,⟨73798, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73671 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73671 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73671
