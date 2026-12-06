import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30689`: IDs 30689 … 30816

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30689 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30689
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30689, by decide⟩,⟨30690, by decide⟩,⟨30691, by decide⟩,⟨30692, by decide⟩,⟨30693, by decide⟩,⟨30694, by decide⟩,⟨30695, by decide⟩,⟨30696, by decide⟩,⟨30697, by decide⟩,⟨30698, by decide⟩,⟨30699, by decide⟩,⟨30700, by decide⟩,⟨30701, by decide⟩,⟨30702, by decide⟩,⟨30703, by decide⟩,⟨30704, by decide⟩]
def part1 : List (Fin 77381) := [⟨30705, by decide⟩,⟨30706, by decide⟩,⟨30707, by decide⟩,⟨30708, by decide⟩,⟨30709, by decide⟩,⟨30710, by decide⟩,⟨30711, by decide⟩,⟨30712, by decide⟩,⟨30713, by decide⟩,⟨30714, by decide⟩,⟨30715, by decide⟩,⟨30716, by decide⟩,⟨30717, by decide⟩,⟨30718, by decide⟩,⟨30719, by decide⟩,⟨30720, by decide⟩]
def part2 : List (Fin 77381) := [⟨30721, by decide⟩,⟨30722, by decide⟩,⟨30723, by decide⟩,⟨30724, by decide⟩,⟨30725, by decide⟩,⟨30726, by decide⟩,⟨30727, by decide⟩,⟨30728, by decide⟩,⟨30729, by decide⟩,⟨30730, by decide⟩,⟨30731, by decide⟩,⟨30732, by decide⟩,⟨30733, by decide⟩,⟨30734, by decide⟩,⟨30735, by decide⟩,⟨30736, by decide⟩]
def part3 : List (Fin 77381) := [⟨30737, by decide⟩,⟨30738, by decide⟩,⟨30739, by decide⟩,⟨30740, by decide⟩,⟨30741, by decide⟩,⟨30742, by decide⟩,⟨30743, by decide⟩,⟨30744, by decide⟩,⟨30745, by decide⟩,⟨30746, by decide⟩,⟨30747, by decide⟩,⟨30748, by decide⟩,⟨30749, by decide⟩,⟨30750, by decide⟩,⟨30751, by decide⟩,⟨30752, by decide⟩]
def part4 : List (Fin 77381) := [⟨30753, by decide⟩,⟨30754, by decide⟩,⟨30755, by decide⟩,⟨30756, by decide⟩,⟨30757, by decide⟩,⟨30758, by decide⟩,⟨30759, by decide⟩,⟨30760, by decide⟩,⟨30761, by decide⟩,⟨30762, by decide⟩,⟨30763, by decide⟩,⟨30764, by decide⟩,⟨30765, by decide⟩,⟨30766, by decide⟩,⟨30767, by decide⟩,⟨30768, by decide⟩]
def part5 : List (Fin 77381) := [⟨30769, by decide⟩,⟨30770, by decide⟩,⟨30771, by decide⟩,⟨30772, by decide⟩,⟨30773, by decide⟩,⟨30774, by decide⟩,⟨30775, by decide⟩,⟨30776, by decide⟩,⟨30777, by decide⟩,⟨30778, by decide⟩,⟨30779, by decide⟩,⟨30780, by decide⟩,⟨30781, by decide⟩,⟨30782, by decide⟩,⟨30783, by decide⟩,⟨30784, by decide⟩]
def part6 : List (Fin 77381) := [⟨30785, by decide⟩,⟨30786, by decide⟩,⟨30787, by decide⟩,⟨30788, by decide⟩,⟨30789, by decide⟩,⟨30790, by decide⟩,⟨30791, by decide⟩,⟨30792, by decide⟩,⟨30793, by decide⟩,⟨30794, by decide⟩,⟨30795, by decide⟩,⟨30796, by decide⟩,⟨30797, by decide⟩,⟨30798, by decide⟩,⟨30799, by decide⟩,⟨30800, by decide⟩]
def part7 : List (Fin 77381) := [⟨30801, by decide⟩,⟨30802, by decide⟩,⟨30803, by decide⟩,⟨30804, by decide⟩,⟨30805, by decide⟩,⟨30806, by decide⟩,⟨30807, by decide⟩,⟨30808, by decide⟩,⟨30809, by decide⟩,⟨30810, by decide⟩,⟨30811, by decide⟩,⟨30812, by decide⟩,⟨30813, by decide⟩,⟨30814, by decide⟩,⟨30815, by decide⟩,⟨30816, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30689 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30689 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30689
