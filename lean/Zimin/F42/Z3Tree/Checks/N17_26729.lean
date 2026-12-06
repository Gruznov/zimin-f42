import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26729`: IDs 26729 … 26856

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26729 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26729
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26729, by decide⟩,⟨26730, by decide⟩,⟨26731, by decide⟩,⟨26732, by decide⟩,⟨26733, by decide⟩,⟨26734, by decide⟩,⟨26735, by decide⟩,⟨26736, by decide⟩,⟨26737, by decide⟩,⟨26738, by decide⟩,⟨26739, by decide⟩,⟨26740, by decide⟩,⟨26741, by decide⟩,⟨26742, by decide⟩,⟨26743, by decide⟩,⟨26744, by decide⟩]
def part1 : List (Fin 77381) := [⟨26745, by decide⟩,⟨26746, by decide⟩,⟨26747, by decide⟩,⟨26748, by decide⟩,⟨26749, by decide⟩,⟨26750, by decide⟩,⟨26751, by decide⟩,⟨26752, by decide⟩,⟨26753, by decide⟩,⟨26754, by decide⟩,⟨26755, by decide⟩,⟨26756, by decide⟩,⟨26757, by decide⟩,⟨26758, by decide⟩,⟨26759, by decide⟩,⟨26760, by decide⟩]
def part2 : List (Fin 77381) := [⟨26761, by decide⟩,⟨26762, by decide⟩,⟨26763, by decide⟩,⟨26764, by decide⟩,⟨26765, by decide⟩,⟨26766, by decide⟩,⟨26767, by decide⟩,⟨26768, by decide⟩,⟨26769, by decide⟩,⟨26770, by decide⟩,⟨26771, by decide⟩,⟨26772, by decide⟩,⟨26773, by decide⟩,⟨26774, by decide⟩,⟨26775, by decide⟩,⟨26776, by decide⟩]
def part3 : List (Fin 77381) := [⟨26777, by decide⟩,⟨26778, by decide⟩,⟨26779, by decide⟩,⟨26780, by decide⟩,⟨26781, by decide⟩,⟨26782, by decide⟩,⟨26783, by decide⟩,⟨26784, by decide⟩,⟨26785, by decide⟩,⟨26786, by decide⟩,⟨26787, by decide⟩,⟨26788, by decide⟩,⟨26789, by decide⟩,⟨26790, by decide⟩,⟨26791, by decide⟩,⟨26792, by decide⟩]
def part4 : List (Fin 77381) := [⟨26793, by decide⟩,⟨26794, by decide⟩,⟨26795, by decide⟩,⟨26796, by decide⟩,⟨26797, by decide⟩,⟨26798, by decide⟩,⟨26799, by decide⟩,⟨26800, by decide⟩,⟨26801, by decide⟩,⟨26802, by decide⟩,⟨26803, by decide⟩,⟨26804, by decide⟩,⟨26805, by decide⟩,⟨26806, by decide⟩,⟨26807, by decide⟩,⟨26808, by decide⟩]
def part5 : List (Fin 77381) := [⟨26809, by decide⟩,⟨26810, by decide⟩,⟨26811, by decide⟩,⟨26812, by decide⟩,⟨26813, by decide⟩,⟨26814, by decide⟩,⟨26815, by decide⟩,⟨26816, by decide⟩,⟨26817, by decide⟩,⟨26818, by decide⟩,⟨26819, by decide⟩,⟨26820, by decide⟩,⟨26821, by decide⟩,⟨26822, by decide⟩,⟨26823, by decide⟩,⟨26824, by decide⟩]
def part6 : List (Fin 77381) := [⟨26825, by decide⟩,⟨26826, by decide⟩,⟨26827, by decide⟩,⟨26828, by decide⟩,⟨26829, by decide⟩,⟨26830, by decide⟩,⟨26831, by decide⟩,⟨26832, by decide⟩,⟨26833, by decide⟩,⟨26834, by decide⟩,⟨26835, by decide⟩,⟨26836, by decide⟩,⟨26837, by decide⟩,⟨26838, by decide⟩,⟨26839, by decide⟩,⟨26840, by decide⟩]
def part7 : List (Fin 77381) := [⟨26841, by decide⟩,⟨26842, by decide⟩,⟨26843, by decide⟩,⟨26844, by decide⟩,⟨26845, by decide⟩,⟨26846, by decide⟩,⟨26847, by decide⟩,⟨26848, by decide⟩,⟨26849, by decide⟩,⟨26850, by decide⟩,⟨26851, by decide⟩,⟨26852, by decide⟩,⟨26853, by decide⟩,⟨26854, by decide⟩,⟨26855, by decide⟩,⟨26856, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26729 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26729 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26729
