import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68699`: IDs 68699 … 68826

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68699 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68699
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68699, by decide⟩,⟨68700, by decide⟩,⟨68701, by decide⟩,⟨68702, by decide⟩,⟨68703, by decide⟩,⟨68704, by decide⟩,⟨68705, by decide⟩,⟨68706, by decide⟩,⟨68707, by decide⟩,⟨68708, by decide⟩,⟨68709, by decide⟩,⟨68710, by decide⟩,⟨68711, by decide⟩,⟨68712, by decide⟩,⟨68713, by decide⟩,⟨68714, by decide⟩]
def part1 : List (Fin 77381) := [⟨68715, by decide⟩,⟨68716, by decide⟩,⟨68717, by decide⟩,⟨68718, by decide⟩,⟨68719, by decide⟩,⟨68720, by decide⟩,⟨68721, by decide⟩,⟨68722, by decide⟩,⟨68723, by decide⟩,⟨68724, by decide⟩,⟨68725, by decide⟩,⟨68726, by decide⟩,⟨68727, by decide⟩,⟨68728, by decide⟩,⟨68729, by decide⟩,⟨68730, by decide⟩]
def part2 : List (Fin 77381) := [⟨68731, by decide⟩,⟨68732, by decide⟩,⟨68733, by decide⟩,⟨68734, by decide⟩,⟨68735, by decide⟩,⟨68736, by decide⟩,⟨68737, by decide⟩,⟨68738, by decide⟩,⟨68739, by decide⟩,⟨68740, by decide⟩,⟨68741, by decide⟩,⟨68742, by decide⟩,⟨68743, by decide⟩,⟨68744, by decide⟩,⟨68745, by decide⟩,⟨68746, by decide⟩]
def part3 : List (Fin 77381) := [⟨68747, by decide⟩,⟨68748, by decide⟩,⟨68749, by decide⟩,⟨68750, by decide⟩,⟨68751, by decide⟩,⟨68752, by decide⟩,⟨68753, by decide⟩,⟨68754, by decide⟩,⟨68755, by decide⟩,⟨68756, by decide⟩,⟨68757, by decide⟩,⟨68758, by decide⟩,⟨68759, by decide⟩,⟨68760, by decide⟩,⟨68761, by decide⟩,⟨68762, by decide⟩]
def part4 : List (Fin 77381) := [⟨68763, by decide⟩,⟨68764, by decide⟩,⟨68765, by decide⟩,⟨68766, by decide⟩,⟨68767, by decide⟩,⟨68768, by decide⟩,⟨68769, by decide⟩,⟨68770, by decide⟩,⟨68771, by decide⟩,⟨68772, by decide⟩,⟨68773, by decide⟩,⟨68774, by decide⟩,⟨68775, by decide⟩,⟨68776, by decide⟩,⟨68777, by decide⟩,⟨68778, by decide⟩]
def part5 : List (Fin 77381) := [⟨68779, by decide⟩,⟨68780, by decide⟩,⟨68781, by decide⟩,⟨68782, by decide⟩,⟨68783, by decide⟩,⟨68784, by decide⟩,⟨68785, by decide⟩,⟨68786, by decide⟩,⟨68787, by decide⟩,⟨68788, by decide⟩,⟨68789, by decide⟩,⟨68790, by decide⟩,⟨68791, by decide⟩,⟨68792, by decide⟩,⟨68793, by decide⟩,⟨68794, by decide⟩]
def part6 : List (Fin 77381) := [⟨68795, by decide⟩,⟨68796, by decide⟩,⟨68797, by decide⟩,⟨68798, by decide⟩,⟨68799, by decide⟩,⟨68800, by decide⟩,⟨68801, by decide⟩,⟨68802, by decide⟩,⟨68803, by decide⟩,⟨68804, by decide⟩,⟨68805, by decide⟩,⟨68806, by decide⟩,⟨68807, by decide⟩,⟨68808, by decide⟩,⟨68809, by decide⟩,⟨68810, by decide⟩]
def part7 : List (Fin 77381) := [⟨68811, by decide⟩,⟨68812, by decide⟩,⟨68813, by decide⟩,⟨68814, by decide⟩,⟨68815, by decide⟩,⟨68816, by decide⟩,⟨68817, by decide⟩,⟨68818, by decide⟩,⟨68819, by decide⟩,⟨68820, by decide⟩,⟨68821, by decide⟩,⟨68822, by decide⟩,⟨68823, by decide⟩,⟨68824, by decide⟩,⟨68825, by decide⟩,⟨68826, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68699 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68699 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68699
