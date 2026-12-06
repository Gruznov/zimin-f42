import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75677`: IDs 75677 … 75804

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75677 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75677
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75677, by decide⟩,⟨75678, by decide⟩,⟨75679, by decide⟩,⟨75680, by decide⟩,⟨75681, by decide⟩,⟨75682, by decide⟩,⟨75683, by decide⟩,⟨75684, by decide⟩,⟨75685, by decide⟩,⟨75686, by decide⟩,⟨75687, by decide⟩,⟨75688, by decide⟩,⟨75689, by decide⟩,⟨75690, by decide⟩,⟨75691, by decide⟩,⟨75692, by decide⟩]
def part1 : List (Fin 77381) := [⟨75693, by decide⟩,⟨75694, by decide⟩,⟨75695, by decide⟩,⟨75696, by decide⟩,⟨75697, by decide⟩,⟨75698, by decide⟩,⟨75699, by decide⟩,⟨75700, by decide⟩,⟨75701, by decide⟩,⟨75702, by decide⟩,⟨75703, by decide⟩,⟨75704, by decide⟩,⟨75705, by decide⟩,⟨75706, by decide⟩,⟨75707, by decide⟩,⟨75708, by decide⟩]
def part2 : List (Fin 77381) := [⟨75709, by decide⟩,⟨75710, by decide⟩,⟨75711, by decide⟩,⟨75712, by decide⟩,⟨75713, by decide⟩,⟨75714, by decide⟩,⟨75715, by decide⟩,⟨75716, by decide⟩,⟨75717, by decide⟩,⟨75718, by decide⟩,⟨75719, by decide⟩,⟨75720, by decide⟩,⟨75721, by decide⟩,⟨75722, by decide⟩,⟨75723, by decide⟩,⟨75724, by decide⟩]
def part3 : List (Fin 77381) := [⟨75725, by decide⟩,⟨75726, by decide⟩,⟨75727, by decide⟩,⟨75728, by decide⟩,⟨75729, by decide⟩,⟨75730, by decide⟩,⟨75731, by decide⟩,⟨75732, by decide⟩,⟨75733, by decide⟩,⟨75734, by decide⟩,⟨75735, by decide⟩,⟨75736, by decide⟩,⟨75737, by decide⟩,⟨75738, by decide⟩,⟨75739, by decide⟩,⟨75740, by decide⟩]
def part4 : List (Fin 77381) := [⟨75741, by decide⟩,⟨75742, by decide⟩,⟨75743, by decide⟩,⟨75744, by decide⟩,⟨75745, by decide⟩,⟨75746, by decide⟩,⟨75747, by decide⟩,⟨75748, by decide⟩,⟨75749, by decide⟩,⟨75750, by decide⟩,⟨75751, by decide⟩,⟨75752, by decide⟩,⟨75753, by decide⟩,⟨75754, by decide⟩,⟨75755, by decide⟩,⟨75756, by decide⟩]
def part5 : List (Fin 77381) := [⟨75757, by decide⟩,⟨75758, by decide⟩,⟨75759, by decide⟩,⟨75760, by decide⟩,⟨75761, by decide⟩,⟨75762, by decide⟩,⟨75763, by decide⟩,⟨75764, by decide⟩,⟨75765, by decide⟩,⟨75766, by decide⟩,⟨75767, by decide⟩,⟨75768, by decide⟩,⟨75769, by decide⟩,⟨75770, by decide⟩,⟨75771, by decide⟩,⟨75772, by decide⟩]
def part6 : List (Fin 77381) := [⟨75773, by decide⟩,⟨75774, by decide⟩,⟨75775, by decide⟩,⟨75776, by decide⟩,⟨75777, by decide⟩,⟨75778, by decide⟩,⟨75779, by decide⟩,⟨75780, by decide⟩,⟨75781, by decide⟩,⟨75782, by decide⟩,⟨75783, by decide⟩,⟨75784, by decide⟩,⟨75785, by decide⟩,⟨75786, by decide⟩,⟨75787, by decide⟩,⟨75788, by decide⟩]
def part7 : List (Fin 77381) := [⟨75789, by decide⟩,⟨75790, by decide⟩,⟨75791, by decide⟩,⟨75792, by decide⟩,⟨75793, by decide⟩,⟨75794, by decide⟩,⟨75795, by decide⟩,⟨75796, by decide⟩,⟨75797, by decide⟩,⟨75798, by decide⟩,⟨75799, by decide⟩,⟨75800, by decide⟩,⟨75801, by decide⟩,⟨75802, by decide⟩,⟨75803, by decide⟩,⟨75804, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75677 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75677 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75677
