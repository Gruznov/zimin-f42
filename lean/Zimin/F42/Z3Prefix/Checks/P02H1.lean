import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P02H1`: IDs 640 … 767

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 2 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P02H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨640, by decide⟩,⟨641, by decide⟩,⟨642, by decide⟩,⟨643, by decide⟩,⟨644, by decide⟩,⟨645, by decide⟩,⟨646, by decide⟩,⟨647, by decide⟩,⟨648, by decide⟩,⟨649, by decide⟩,⟨650, by decide⟩,⟨651, by decide⟩,⟨652, by decide⟩,⟨653, by decide⟩,⟨654, by decide⟩,⟨655, by decide⟩]
def part1 : List (Fin 77381) := [⟨656, by decide⟩,⟨657, by decide⟩,⟨658, by decide⟩,⟨659, by decide⟩,⟨660, by decide⟩,⟨661, by decide⟩,⟨662, by decide⟩,⟨663, by decide⟩,⟨664, by decide⟩,⟨665, by decide⟩,⟨666, by decide⟩,⟨667, by decide⟩,⟨668, by decide⟩,⟨669, by decide⟩,⟨670, by decide⟩,⟨671, by decide⟩]
def part2 : List (Fin 77381) := [⟨672, by decide⟩,⟨673, by decide⟩,⟨674, by decide⟩,⟨675, by decide⟩,⟨676, by decide⟩,⟨677, by decide⟩,⟨678, by decide⟩,⟨679, by decide⟩,⟨680, by decide⟩,⟨681, by decide⟩,⟨682, by decide⟩,⟨683, by decide⟩,⟨684, by decide⟩,⟨685, by decide⟩,⟨686, by decide⟩,⟨687, by decide⟩]
def part3 : List (Fin 77381) := [⟨688, by decide⟩,⟨689, by decide⟩,⟨690, by decide⟩,⟨691, by decide⟩,⟨692, by decide⟩,⟨693, by decide⟩,⟨694, by decide⟩,⟨695, by decide⟩,⟨696, by decide⟩,⟨697, by decide⟩,⟨698, by decide⟩,⟨699, by decide⟩,⟨700, by decide⟩,⟨701, by decide⟩,⟨702, by decide⟩,⟨703, by decide⟩]
def part4 : List (Fin 77381) := [⟨704, by decide⟩,⟨705, by decide⟩,⟨706, by decide⟩,⟨707, by decide⟩,⟨708, by decide⟩,⟨709, by decide⟩,⟨710, by decide⟩,⟨711, by decide⟩,⟨712, by decide⟩,⟨713, by decide⟩,⟨714, by decide⟩,⟨715, by decide⟩,⟨716, by decide⟩,⟨717, by decide⟩,⟨718, by decide⟩,⟨719, by decide⟩]
def part5 : List (Fin 77381) := [⟨720, by decide⟩,⟨721, by decide⟩,⟨722, by decide⟩,⟨723, by decide⟩,⟨724, by decide⟩,⟨725, by decide⟩,⟨726, by decide⟩,⟨727, by decide⟩,⟨728, by decide⟩,⟨729, by decide⟩,⟨730, by decide⟩,⟨731, by decide⟩,⟨732, by decide⟩,⟨733, by decide⟩,⟨734, by decide⟩,⟨735, by decide⟩]
def part6 : List (Fin 77381) := [⟨736, by decide⟩,⟨737, by decide⟩,⟨738, by decide⟩,⟨739, by decide⟩,⟨740, by decide⟩,⟨741, by decide⟩,⟨742, by decide⟩,⟨743, by decide⟩,⟨744, by decide⟩,⟨745, by decide⟩,⟨746, by decide⟩,⟨747, by decide⟩,⟨748, by decide⟩,⟨749, by decide⟩,⟨750, by decide⟩,⟨751, by decide⟩]
def part7 : List (Fin 77381) := [⟨752, by decide⟩,⟨753, by decide⟩,⟨754, by decide⟩,⟨755, by decide⟩,⟨756, by decide⟩,⟨757, by decide⟩,⟨758, by decide⟩,⟨759, by decide⟩,⟨760, by decide⟩,⟨761, by decide⟩,⟨762, by decide⟩,⟨763, by decide⟩,⟨764, by decide⟩,⟨765, by decide⟩,⟨766, by decide⟩,⟨767, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨2, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨2, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P02H1
