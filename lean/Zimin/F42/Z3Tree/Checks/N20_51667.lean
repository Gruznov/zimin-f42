import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51667`: IDs 51667 … 51794

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51667 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51667
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51667, by decide⟩,⟨51668, by decide⟩,⟨51669, by decide⟩,⟨51670, by decide⟩,⟨51671, by decide⟩,⟨51672, by decide⟩,⟨51673, by decide⟩,⟨51674, by decide⟩,⟨51675, by decide⟩,⟨51676, by decide⟩,⟨51677, by decide⟩,⟨51678, by decide⟩,⟨51679, by decide⟩,⟨51680, by decide⟩,⟨51681, by decide⟩,⟨51682, by decide⟩]
def part1 : List (Fin 77381) := [⟨51683, by decide⟩,⟨51684, by decide⟩,⟨51685, by decide⟩,⟨51686, by decide⟩,⟨51687, by decide⟩,⟨51688, by decide⟩,⟨51689, by decide⟩,⟨51690, by decide⟩,⟨51691, by decide⟩,⟨51692, by decide⟩,⟨51693, by decide⟩,⟨51694, by decide⟩,⟨51695, by decide⟩,⟨51696, by decide⟩,⟨51697, by decide⟩,⟨51698, by decide⟩]
def part2 : List (Fin 77381) := [⟨51699, by decide⟩,⟨51700, by decide⟩,⟨51701, by decide⟩,⟨51702, by decide⟩,⟨51703, by decide⟩,⟨51704, by decide⟩,⟨51705, by decide⟩,⟨51706, by decide⟩,⟨51707, by decide⟩,⟨51708, by decide⟩,⟨51709, by decide⟩,⟨51710, by decide⟩,⟨51711, by decide⟩,⟨51712, by decide⟩,⟨51713, by decide⟩,⟨51714, by decide⟩]
def part3 : List (Fin 77381) := [⟨51715, by decide⟩,⟨51716, by decide⟩,⟨51717, by decide⟩,⟨51718, by decide⟩,⟨51719, by decide⟩,⟨51720, by decide⟩,⟨51721, by decide⟩,⟨51722, by decide⟩,⟨51723, by decide⟩,⟨51724, by decide⟩,⟨51725, by decide⟩,⟨51726, by decide⟩,⟨51727, by decide⟩,⟨51728, by decide⟩,⟨51729, by decide⟩,⟨51730, by decide⟩]
def part4 : List (Fin 77381) := [⟨51731, by decide⟩,⟨51732, by decide⟩,⟨51733, by decide⟩,⟨51734, by decide⟩,⟨51735, by decide⟩,⟨51736, by decide⟩,⟨51737, by decide⟩,⟨51738, by decide⟩,⟨51739, by decide⟩,⟨51740, by decide⟩,⟨51741, by decide⟩,⟨51742, by decide⟩,⟨51743, by decide⟩,⟨51744, by decide⟩,⟨51745, by decide⟩,⟨51746, by decide⟩]
def part5 : List (Fin 77381) := [⟨51747, by decide⟩,⟨51748, by decide⟩,⟨51749, by decide⟩,⟨51750, by decide⟩,⟨51751, by decide⟩,⟨51752, by decide⟩,⟨51753, by decide⟩,⟨51754, by decide⟩,⟨51755, by decide⟩,⟨51756, by decide⟩,⟨51757, by decide⟩,⟨51758, by decide⟩,⟨51759, by decide⟩,⟨51760, by decide⟩,⟨51761, by decide⟩,⟨51762, by decide⟩]
def part6 : List (Fin 77381) := [⟨51763, by decide⟩,⟨51764, by decide⟩,⟨51765, by decide⟩,⟨51766, by decide⟩,⟨51767, by decide⟩,⟨51768, by decide⟩,⟨51769, by decide⟩,⟨51770, by decide⟩,⟨51771, by decide⟩,⟨51772, by decide⟩,⟨51773, by decide⟩,⟨51774, by decide⟩,⟨51775, by decide⟩,⟨51776, by decide⟩,⟨51777, by decide⟩,⟨51778, by decide⟩]
def part7 : List (Fin 77381) := [⟨51779, by decide⟩,⟨51780, by decide⟩,⟨51781, by decide⟩,⟨51782, by decide⟩,⟨51783, by decide⟩,⟨51784, by decide⟩,⟨51785, by decide⟩,⟨51786, by decide⟩,⟨51787, by decide⟩,⟨51788, by decide⟩,⟨51789, by decide⟩,⟨51790, by decide⟩,⟨51791, by decide⟩,⟨51792, by decide⟩,⟨51793, by decide⟩,⟨51794, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51667 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51667 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51667
