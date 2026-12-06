import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47699`: IDs 47699 … 47826

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47699 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47699
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47699, by decide⟩,⟨47700, by decide⟩,⟨47701, by decide⟩,⟨47702, by decide⟩,⟨47703, by decide⟩,⟨47704, by decide⟩,⟨47705, by decide⟩,⟨47706, by decide⟩,⟨47707, by decide⟩,⟨47708, by decide⟩,⟨47709, by decide⟩,⟨47710, by decide⟩,⟨47711, by decide⟩,⟨47712, by decide⟩,⟨47713, by decide⟩,⟨47714, by decide⟩]
def part1 : List (Fin 77381) := [⟨47715, by decide⟩,⟨47716, by decide⟩,⟨47717, by decide⟩,⟨47718, by decide⟩,⟨47719, by decide⟩,⟨47720, by decide⟩,⟨47721, by decide⟩,⟨47722, by decide⟩,⟨47723, by decide⟩,⟨47724, by decide⟩,⟨47725, by decide⟩,⟨47726, by decide⟩,⟨47727, by decide⟩,⟨47728, by decide⟩,⟨47729, by decide⟩,⟨47730, by decide⟩]
def part2 : List (Fin 77381) := [⟨47731, by decide⟩,⟨47732, by decide⟩,⟨47733, by decide⟩,⟨47734, by decide⟩,⟨47735, by decide⟩,⟨47736, by decide⟩,⟨47737, by decide⟩,⟨47738, by decide⟩,⟨47739, by decide⟩,⟨47740, by decide⟩,⟨47741, by decide⟩,⟨47742, by decide⟩,⟨47743, by decide⟩,⟨47744, by decide⟩,⟨47745, by decide⟩,⟨47746, by decide⟩]
def part3 : List (Fin 77381) := [⟨47747, by decide⟩,⟨47748, by decide⟩,⟨47749, by decide⟩,⟨47750, by decide⟩,⟨47751, by decide⟩,⟨47752, by decide⟩,⟨47753, by decide⟩,⟨47754, by decide⟩,⟨47755, by decide⟩,⟨47756, by decide⟩,⟨47757, by decide⟩,⟨47758, by decide⟩,⟨47759, by decide⟩,⟨47760, by decide⟩,⟨47761, by decide⟩,⟨47762, by decide⟩]
def part4 : List (Fin 77381) := [⟨47763, by decide⟩,⟨47764, by decide⟩,⟨47765, by decide⟩,⟨47766, by decide⟩,⟨47767, by decide⟩,⟨47768, by decide⟩,⟨47769, by decide⟩,⟨47770, by decide⟩,⟨47771, by decide⟩,⟨47772, by decide⟩,⟨47773, by decide⟩,⟨47774, by decide⟩,⟨47775, by decide⟩,⟨47776, by decide⟩,⟨47777, by decide⟩,⟨47778, by decide⟩]
def part5 : List (Fin 77381) := [⟨47779, by decide⟩,⟨47780, by decide⟩,⟨47781, by decide⟩,⟨47782, by decide⟩,⟨47783, by decide⟩,⟨47784, by decide⟩,⟨47785, by decide⟩,⟨47786, by decide⟩,⟨47787, by decide⟩,⟨47788, by decide⟩,⟨47789, by decide⟩,⟨47790, by decide⟩,⟨47791, by decide⟩,⟨47792, by decide⟩,⟨47793, by decide⟩,⟨47794, by decide⟩]
def part6 : List (Fin 77381) := [⟨47795, by decide⟩,⟨47796, by decide⟩,⟨47797, by decide⟩,⟨47798, by decide⟩,⟨47799, by decide⟩,⟨47800, by decide⟩,⟨47801, by decide⟩,⟨47802, by decide⟩,⟨47803, by decide⟩,⟨47804, by decide⟩,⟨47805, by decide⟩,⟨47806, by decide⟩,⟨47807, by decide⟩,⟨47808, by decide⟩,⟨47809, by decide⟩,⟨47810, by decide⟩]
def part7 : List (Fin 77381) := [⟨47811, by decide⟩,⟨47812, by decide⟩,⟨47813, by decide⟩,⟨47814, by decide⟩,⟨47815, by decide⟩,⟨47816, by decide⟩,⟨47817, by decide⟩,⟨47818, by decide⟩,⟨47819, by decide⟩,⟨47820, by decide⟩,⟨47821, by decide⟩,⟨47822, by decide⟩,⟨47823, by decide⟩,⟨47824, by decide⟩,⟨47825, by decide⟩,⟨47826, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47699 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47699 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47699
