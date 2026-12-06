import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74695`: IDs 74695 … 74822

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74695 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74695
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74695, by decide⟩,⟨74696, by decide⟩,⟨74697, by decide⟩,⟨74698, by decide⟩,⟨74699, by decide⟩,⟨74700, by decide⟩,⟨74701, by decide⟩,⟨74702, by decide⟩,⟨74703, by decide⟩,⟨74704, by decide⟩,⟨74705, by decide⟩,⟨74706, by decide⟩,⟨74707, by decide⟩,⟨74708, by decide⟩,⟨74709, by decide⟩,⟨74710, by decide⟩]
def part1 : List (Fin 77381) := [⟨74711, by decide⟩,⟨74712, by decide⟩,⟨74713, by decide⟩,⟨74714, by decide⟩,⟨74715, by decide⟩,⟨74716, by decide⟩,⟨74717, by decide⟩,⟨74718, by decide⟩,⟨74719, by decide⟩,⟨74720, by decide⟩,⟨74721, by decide⟩,⟨74722, by decide⟩,⟨74723, by decide⟩,⟨74724, by decide⟩,⟨74725, by decide⟩,⟨74726, by decide⟩]
def part2 : List (Fin 77381) := [⟨74727, by decide⟩,⟨74728, by decide⟩,⟨74729, by decide⟩,⟨74730, by decide⟩,⟨74731, by decide⟩,⟨74732, by decide⟩,⟨74733, by decide⟩,⟨74734, by decide⟩,⟨74735, by decide⟩,⟨74736, by decide⟩,⟨74737, by decide⟩,⟨74738, by decide⟩,⟨74739, by decide⟩,⟨74740, by decide⟩,⟨74741, by decide⟩,⟨74742, by decide⟩]
def part3 : List (Fin 77381) := [⟨74743, by decide⟩,⟨74744, by decide⟩,⟨74745, by decide⟩,⟨74746, by decide⟩,⟨74747, by decide⟩,⟨74748, by decide⟩,⟨74749, by decide⟩,⟨74750, by decide⟩,⟨74751, by decide⟩,⟨74752, by decide⟩,⟨74753, by decide⟩,⟨74754, by decide⟩,⟨74755, by decide⟩,⟨74756, by decide⟩,⟨74757, by decide⟩,⟨74758, by decide⟩]
def part4 : List (Fin 77381) := [⟨74759, by decide⟩,⟨74760, by decide⟩,⟨74761, by decide⟩,⟨74762, by decide⟩,⟨74763, by decide⟩,⟨74764, by decide⟩,⟨74765, by decide⟩,⟨74766, by decide⟩,⟨74767, by decide⟩,⟨74768, by decide⟩,⟨74769, by decide⟩,⟨74770, by decide⟩,⟨74771, by decide⟩,⟨74772, by decide⟩,⟨74773, by decide⟩,⟨74774, by decide⟩]
def part5 : List (Fin 77381) := [⟨74775, by decide⟩,⟨74776, by decide⟩,⟨74777, by decide⟩,⟨74778, by decide⟩,⟨74779, by decide⟩,⟨74780, by decide⟩,⟨74781, by decide⟩,⟨74782, by decide⟩,⟨74783, by decide⟩,⟨74784, by decide⟩,⟨74785, by decide⟩,⟨74786, by decide⟩,⟨74787, by decide⟩,⟨74788, by decide⟩,⟨74789, by decide⟩,⟨74790, by decide⟩]
def part6 : List (Fin 77381) := [⟨74791, by decide⟩,⟨74792, by decide⟩,⟨74793, by decide⟩,⟨74794, by decide⟩,⟨74795, by decide⟩,⟨74796, by decide⟩,⟨74797, by decide⟩,⟨74798, by decide⟩,⟨74799, by decide⟩,⟨74800, by decide⟩,⟨74801, by decide⟩,⟨74802, by decide⟩,⟨74803, by decide⟩,⟨74804, by decide⟩,⟨74805, by decide⟩,⟨74806, by decide⟩]
def part7 : List (Fin 77381) := [⟨74807, by decide⟩,⟨74808, by decide⟩,⟨74809, by decide⟩,⟨74810, by decide⟩,⟨74811, by decide⟩,⟨74812, by decide⟩,⟨74813, by decide⟩,⟨74814, by decide⟩,⟨74815, by decide⟩,⟨74816, by decide⟩,⟨74817, by decide⟩,⟨74818, by decide⟩,⟨74819, by decide⟩,⟨74820, by decide⟩,⟨74821, by decide⟩,⟨74822, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74695 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74695 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74695
