import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31713`: IDs 31713 … 31840

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31713 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31713
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31713, by decide⟩,⟨31714, by decide⟩,⟨31715, by decide⟩,⟨31716, by decide⟩,⟨31717, by decide⟩,⟨31718, by decide⟩,⟨31719, by decide⟩,⟨31720, by decide⟩,⟨31721, by decide⟩,⟨31722, by decide⟩,⟨31723, by decide⟩,⟨31724, by decide⟩,⟨31725, by decide⟩,⟨31726, by decide⟩,⟨31727, by decide⟩,⟨31728, by decide⟩]
def part1 : List (Fin 77381) := [⟨31729, by decide⟩,⟨31730, by decide⟩,⟨31731, by decide⟩,⟨31732, by decide⟩,⟨31733, by decide⟩,⟨31734, by decide⟩,⟨31735, by decide⟩,⟨31736, by decide⟩,⟨31737, by decide⟩,⟨31738, by decide⟩,⟨31739, by decide⟩,⟨31740, by decide⟩,⟨31741, by decide⟩,⟨31742, by decide⟩,⟨31743, by decide⟩,⟨31744, by decide⟩]
def part2 : List (Fin 77381) := [⟨31745, by decide⟩,⟨31746, by decide⟩,⟨31747, by decide⟩,⟨31748, by decide⟩,⟨31749, by decide⟩,⟨31750, by decide⟩,⟨31751, by decide⟩,⟨31752, by decide⟩,⟨31753, by decide⟩,⟨31754, by decide⟩,⟨31755, by decide⟩,⟨31756, by decide⟩,⟨31757, by decide⟩,⟨31758, by decide⟩,⟨31759, by decide⟩,⟨31760, by decide⟩]
def part3 : List (Fin 77381) := [⟨31761, by decide⟩,⟨31762, by decide⟩,⟨31763, by decide⟩,⟨31764, by decide⟩,⟨31765, by decide⟩,⟨31766, by decide⟩,⟨31767, by decide⟩,⟨31768, by decide⟩,⟨31769, by decide⟩,⟨31770, by decide⟩,⟨31771, by decide⟩,⟨31772, by decide⟩,⟨31773, by decide⟩,⟨31774, by decide⟩,⟨31775, by decide⟩,⟨31776, by decide⟩]
def part4 : List (Fin 77381) := [⟨31777, by decide⟩,⟨31778, by decide⟩,⟨31779, by decide⟩,⟨31780, by decide⟩,⟨31781, by decide⟩,⟨31782, by decide⟩,⟨31783, by decide⟩,⟨31784, by decide⟩,⟨31785, by decide⟩,⟨31786, by decide⟩,⟨31787, by decide⟩,⟨31788, by decide⟩,⟨31789, by decide⟩,⟨31790, by decide⟩,⟨31791, by decide⟩,⟨31792, by decide⟩]
def part5 : List (Fin 77381) := [⟨31793, by decide⟩,⟨31794, by decide⟩,⟨31795, by decide⟩,⟨31796, by decide⟩,⟨31797, by decide⟩,⟨31798, by decide⟩,⟨31799, by decide⟩,⟨31800, by decide⟩,⟨31801, by decide⟩,⟨31802, by decide⟩,⟨31803, by decide⟩,⟨31804, by decide⟩,⟨31805, by decide⟩,⟨31806, by decide⟩,⟨31807, by decide⟩,⟨31808, by decide⟩]
def part6 : List (Fin 77381) := [⟨31809, by decide⟩,⟨31810, by decide⟩,⟨31811, by decide⟩,⟨31812, by decide⟩,⟨31813, by decide⟩,⟨31814, by decide⟩,⟨31815, by decide⟩,⟨31816, by decide⟩,⟨31817, by decide⟩,⟨31818, by decide⟩,⟨31819, by decide⟩,⟨31820, by decide⟩,⟨31821, by decide⟩,⟨31822, by decide⟩,⟨31823, by decide⟩,⟨31824, by decide⟩]
def part7 : List (Fin 77381) := [⟨31825, by decide⟩,⟨31826, by decide⟩,⟨31827, by decide⟩,⟨31828, by decide⟩,⟨31829, by decide⟩,⟨31830, by decide⟩,⟨31831, by decide⟩,⟨31832, by decide⟩,⟨31833, by decide⟩,⟨31834, by decide⟩,⟨31835, by decide⟩,⟨31836, by decide⟩,⟨31837, by decide⟩,⟨31838, by decide⟩,⟨31839, by decide⟩,⟨31840, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31713 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31713 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31713
