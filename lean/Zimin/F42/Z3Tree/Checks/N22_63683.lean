import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63683`: IDs 63683 … 63810

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63683 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63683
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63683, by decide⟩,⟨63684, by decide⟩,⟨63685, by decide⟩,⟨63686, by decide⟩,⟨63687, by decide⟩,⟨63688, by decide⟩,⟨63689, by decide⟩,⟨63690, by decide⟩,⟨63691, by decide⟩,⟨63692, by decide⟩,⟨63693, by decide⟩,⟨63694, by decide⟩,⟨63695, by decide⟩,⟨63696, by decide⟩,⟨63697, by decide⟩,⟨63698, by decide⟩]
def part1 : List (Fin 77381) := [⟨63699, by decide⟩,⟨63700, by decide⟩,⟨63701, by decide⟩,⟨63702, by decide⟩,⟨63703, by decide⟩,⟨63704, by decide⟩,⟨63705, by decide⟩,⟨63706, by decide⟩,⟨63707, by decide⟩,⟨63708, by decide⟩,⟨63709, by decide⟩,⟨63710, by decide⟩,⟨63711, by decide⟩,⟨63712, by decide⟩,⟨63713, by decide⟩,⟨63714, by decide⟩]
def part2 : List (Fin 77381) := [⟨63715, by decide⟩,⟨63716, by decide⟩,⟨63717, by decide⟩,⟨63718, by decide⟩,⟨63719, by decide⟩,⟨63720, by decide⟩,⟨63721, by decide⟩,⟨63722, by decide⟩,⟨63723, by decide⟩,⟨63724, by decide⟩,⟨63725, by decide⟩,⟨63726, by decide⟩,⟨63727, by decide⟩,⟨63728, by decide⟩,⟨63729, by decide⟩,⟨63730, by decide⟩]
def part3 : List (Fin 77381) := [⟨63731, by decide⟩,⟨63732, by decide⟩,⟨63733, by decide⟩,⟨63734, by decide⟩,⟨63735, by decide⟩,⟨63736, by decide⟩,⟨63737, by decide⟩,⟨63738, by decide⟩,⟨63739, by decide⟩,⟨63740, by decide⟩,⟨63741, by decide⟩,⟨63742, by decide⟩,⟨63743, by decide⟩,⟨63744, by decide⟩,⟨63745, by decide⟩,⟨63746, by decide⟩]
def part4 : List (Fin 77381) := [⟨63747, by decide⟩,⟨63748, by decide⟩,⟨63749, by decide⟩,⟨63750, by decide⟩,⟨63751, by decide⟩,⟨63752, by decide⟩,⟨63753, by decide⟩,⟨63754, by decide⟩,⟨63755, by decide⟩,⟨63756, by decide⟩,⟨63757, by decide⟩,⟨63758, by decide⟩,⟨63759, by decide⟩,⟨63760, by decide⟩,⟨63761, by decide⟩,⟨63762, by decide⟩]
def part5 : List (Fin 77381) := [⟨63763, by decide⟩,⟨63764, by decide⟩,⟨63765, by decide⟩,⟨63766, by decide⟩,⟨63767, by decide⟩,⟨63768, by decide⟩,⟨63769, by decide⟩,⟨63770, by decide⟩,⟨63771, by decide⟩,⟨63772, by decide⟩,⟨63773, by decide⟩,⟨63774, by decide⟩,⟨63775, by decide⟩,⟨63776, by decide⟩,⟨63777, by decide⟩,⟨63778, by decide⟩]
def part6 : List (Fin 77381) := [⟨63779, by decide⟩,⟨63780, by decide⟩,⟨63781, by decide⟩,⟨63782, by decide⟩,⟨63783, by decide⟩,⟨63784, by decide⟩,⟨63785, by decide⟩,⟨63786, by decide⟩,⟨63787, by decide⟩,⟨63788, by decide⟩,⟨63789, by decide⟩,⟨63790, by decide⟩,⟨63791, by decide⟩,⟨63792, by decide⟩,⟨63793, by decide⟩,⟨63794, by decide⟩]
def part7 : List (Fin 77381) := [⟨63795, by decide⟩,⟨63796, by decide⟩,⟨63797, by decide⟩,⟨63798, by decide⟩,⟨63799, by decide⟩,⟨63800, by decide⟩,⟨63801, by decide⟩,⟨63802, by decide⟩,⟨63803, by decide⟩,⟨63804, by decide⟩,⟨63805, by decide⟩,⟨63806, by decide⟩,⟨63807, by decide⟩,⟨63808, by decide⟩,⟨63809, by decide⟩,⟨63810, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63683 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63683 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63683
