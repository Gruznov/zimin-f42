import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64707`: IDs 64707 … 64834

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64707 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64707
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64707, by decide⟩,⟨64708, by decide⟩,⟨64709, by decide⟩,⟨64710, by decide⟩,⟨64711, by decide⟩,⟨64712, by decide⟩,⟨64713, by decide⟩,⟨64714, by decide⟩,⟨64715, by decide⟩,⟨64716, by decide⟩,⟨64717, by decide⟩,⟨64718, by decide⟩,⟨64719, by decide⟩,⟨64720, by decide⟩,⟨64721, by decide⟩,⟨64722, by decide⟩]
def part1 : List (Fin 77381) := [⟨64723, by decide⟩,⟨64724, by decide⟩,⟨64725, by decide⟩,⟨64726, by decide⟩,⟨64727, by decide⟩,⟨64728, by decide⟩,⟨64729, by decide⟩,⟨64730, by decide⟩,⟨64731, by decide⟩,⟨64732, by decide⟩,⟨64733, by decide⟩,⟨64734, by decide⟩,⟨64735, by decide⟩,⟨64736, by decide⟩,⟨64737, by decide⟩,⟨64738, by decide⟩]
def part2 : List (Fin 77381) := [⟨64739, by decide⟩,⟨64740, by decide⟩,⟨64741, by decide⟩,⟨64742, by decide⟩,⟨64743, by decide⟩,⟨64744, by decide⟩,⟨64745, by decide⟩,⟨64746, by decide⟩,⟨64747, by decide⟩,⟨64748, by decide⟩,⟨64749, by decide⟩,⟨64750, by decide⟩,⟨64751, by decide⟩,⟨64752, by decide⟩,⟨64753, by decide⟩,⟨64754, by decide⟩]
def part3 : List (Fin 77381) := [⟨64755, by decide⟩,⟨64756, by decide⟩,⟨64757, by decide⟩,⟨64758, by decide⟩,⟨64759, by decide⟩,⟨64760, by decide⟩,⟨64761, by decide⟩,⟨64762, by decide⟩,⟨64763, by decide⟩,⟨64764, by decide⟩,⟨64765, by decide⟩,⟨64766, by decide⟩,⟨64767, by decide⟩,⟨64768, by decide⟩,⟨64769, by decide⟩,⟨64770, by decide⟩]
def part4 : List (Fin 77381) := [⟨64771, by decide⟩,⟨64772, by decide⟩,⟨64773, by decide⟩,⟨64774, by decide⟩,⟨64775, by decide⟩,⟨64776, by decide⟩,⟨64777, by decide⟩,⟨64778, by decide⟩,⟨64779, by decide⟩,⟨64780, by decide⟩,⟨64781, by decide⟩,⟨64782, by decide⟩,⟨64783, by decide⟩,⟨64784, by decide⟩,⟨64785, by decide⟩,⟨64786, by decide⟩]
def part5 : List (Fin 77381) := [⟨64787, by decide⟩,⟨64788, by decide⟩,⟨64789, by decide⟩,⟨64790, by decide⟩,⟨64791, by decide⟩,⟨64792, by decide⟩,⟨64793, by decide⟩,⟨64794, by decide⟩,⟨64795, by decide⟩,⟨64796, by decide⟩,⟨64797, by decide⟩,⟨64798, by decide⟩,⟨64799, by decide⟩,⟨64800, by decide⟩,⟨64801, by decide⟩,⟨64802, by decide⟩]
def part6 : List (Fin 77381) := [⟨64803, by decide⟩,⟨64804, by decide⟩,⟨64805, by decide⟩,⟨64806, by decide⟩,⟨64807, by decide⟩,⟨64808, by decide⟩,⟨64809, by decide⟩,⟨64810, by decide⟩,⟨64811, by decide⟩,⟨64812, by decide⟩,⟨64813, by decide⟩,⟨64814, by decide⟩,⟨64815, by decide⟩,⟨64816, by decide⟩,⟨64817, by decide⟩,⟨64818, by decide⟩]
def part7 : List (Fin 77381) := [⟨64819, by decide⟩,⟨64820, by decide⟩,⟨64821, by decide⟩,⟨64822, by decide⟩,⟨64823, by decide⟩,⟨64824, by decide⟩,⟨64825, by decide⟩,⟨64826, by decide⟩,⟨64827, by decide⟩,⟨64828, by decide⟩,⟨64829, by decide⟩,⟨64830, by decide⟩,⟨64831, by decide⟩,⟨64832, by decide⟩,⟨64833, by decide⟩,⟨64834, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64707 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64707 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64707
