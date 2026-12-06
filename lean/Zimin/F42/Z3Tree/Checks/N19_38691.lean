import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38691`: IDs 38691 … 38818

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38691 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38691
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38691, by decide⟩,⟨38692, by decide⟩,⟨38693, by decide⟩,⟨38694, by decide⟩,⟨38695, by decide⟩,⟨38696, by decide⟩,⟨38697, by decide⟩,⟨38698, by decide⟩,⟨38699, by decide⟩,⟨38700, by decide⟩,⟨38701, by decide⟩,⟨38702, by decide⟩,⟨38703, by decide⟩,⟨38704, by decide⟩,⟨38705, by decide⟩,⟨38706, by decide⟩]
def part1 : List (Fin 77381) := [⟨38707, by decide⟩,⟨38708, by decide⟩,⟨38709, by decide⟩,⟨38710, by decide⟩,⟨38711, by decide⟩,⟨38712, by decide⟩,⟨38713, by decide⟩,⟨38714, by decide⟩,⟨38715, by decide⟩,⟨38716, by decide⟩,⟨38717, by decide⟩,⟨38718, by decide⟩,⟨38719, by decide⟩,⟨38720, by decide⟩,⟨38721, by decide⟩,⟨38722, by decide⟩]
def part2 : List (Fin 77381) := [⟨38723, by decide⟩,⟨38724, by decide⟩,⟨38725, by decide⟩,⟨38726, by decide⟩,⟨38727, by decide⟩,⟨38728, by decide⟩,⟨38729, by decide⟩,⟨38730, by decide⟩,⟨38731, by decide⟩,⟨38732, by decide⟩,⟨38733, by decide⟩,⟨38734, by decide⟩,⟨38735, by decide⟩,⟨38736, by decide⟩,⟨38737, by decide⟩,⟨38738, by decide⟩]
def part3 : List (Fin 77381) := [⟨38739, by decide⟩,⟨38740, by decide⟩,⟨38741, by decide⟩,⟨38742, by decide⟩,⟨38743, by decide⟩,⟨38744, by decide⟩,⟨38745, by decide⟩,⟨38746, by decide⟩,⟨38747, by decide⟩,⟨38748, by decide⟩,⟨38749, by decide⟩,⟨38750, by decide⟩,⟨38751, by decide⟩,⟨38752, by decide⟩,⟨38753, by decide⟩,⟨38754, by decide⟩]
def part4 : List (Fin 77381) := [⟨38755, by decide⟩,⟨38756, by decide⟩,⟨38757, by decide⟩,⟨38758, by decide⟩,⟨38759, by decide⟩,⟨38760, by decide⟩,⟨38761, by decide⟩,⟨38762, by decide⟩,⟨38763, by decide⟩,⟨38764, by decide⟩,⟨38765, by decide⟩,⟨38766, by decide⟩,⟨38767, by decide⟩,⟨38768, by decide⟩,⟨38769, by decide⟩,⟨38770, by decide⟩]
def part5 : List (Fin 77381) := [⟨38771, by decide⟩,⟨38772, by decide⟩,⟨38773, by decide⟩,⟨38774, by decide⟩,⟨38775, by decide⟩,⟨38776, by decide⟩,⟨38777, by decide⟩,⟨38778, by decide⟩,⟨38779, by decide⟩,⟨38780, by decide⟩,⟨38781, by decide⟩,⟨38782, by decide⟩,⟨38783, by decide⟩,⟨38784, by decide⟩,⟨38785, by decide⟩,⟨38786, by decide⟩]
def part6 : List (Fin 77381) := [⟨38787, by decide⟩,⟨38788, by decide⟩,⟨38789, by decide⟩,⟨38790, by decide⟩,⟨38791, by decide⟩,⟨38792, by decide⟩,⟨38793, by decide⟩,⟨38794, by decide⟩,⟨38795, by decide⟩,⟨38796, by decide⟩,⟨38797, by decide⟩,⟨38798, by decide⟩,⟨38799, by decide⟩,⟨38800, by decide⟩,⟨38801, by decide⟩,⟨38802, by decide⟩]
def part7 : List (Fin 77381) := [⟨38803, by decide⟩,⟨38804, by decide⟩,⟨38805, by decide⟩,⟨38806, by decide⟩,⟨38807, by decide⟩,⟨38808, by decide⟩,⟨38809, by decide⟩,⟨38810, by decide⟩,⟨38811, by decide⟩,⟨38812, by decide⟩,⟨38813, by decide⟩,⟨38814, by decide⟩,⟨38815, by decide⟩,⟨38816, by decide⟩,⟨38817, by decide⟩,⟨38818, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38691 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38691 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38691
