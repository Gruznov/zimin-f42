import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58779`: IDs 58779 … 58906

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58779 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58779
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58779, by decide⟩,⟨58780, by decide⟩,⟨58781, by decide⟩,⟨58782, by decide⟩,⟨58783, by decide⟩,⟨58784, by decide⟩,⟨58785, by decide⟩,⟨58786, by decide⟩,⟨58787, by decide⟩,⟨58788, by decide⟩,⟨58789, by decide⟩,⟨58790, by decide⟩,⟨58791, by decide⟩,⟨58792, by decide⟩,⟨58793, by decide⟩,⟨58794, by decide⟩]
def part1 : List (Fin 77381) := [⟨58795, by decide⟩,⟨58796, by decide⟩,⟨58797, by decide⟩,⟨58798, by decide⟩,⟨58799, by decide⟩,⟨58800, by decide⟩,⟨58801, by decide⟩,⟨58802, by decide⟩,⟨58803, by decide⟩,⟨58804, by decide⟩,⟨58805, by decide⟩,⟨58806, by decide⟩,⟨58807, by decide⟩,⟨58808, by decide⟩,⟨58809, by decide⟩,⟨58810, by decide⟩]
def part2 : List (Fin 77381) := [⟨58811, by decide⟩,⟨58812, by decide⟩,⟨58813, by decide⟩,⟨58814, by decide⟩,⟨58815, by decide⟩,⟨58816, by decide⟩,⟨58817, by decide⟩,⟨58818, by decide⟩,⟨58819, by decide⟩,⟨58820, by decide⟩,⟨58821, by decide⟩,⟨58822, by decide⟩,⟨58823, by decide⟩,⟨58824, by decide⟩,⟨58825, by decide⟩,⟨58826, by decide⟩]
def part3 : List (Fin 77381) := [⟨58827, by decide⟩,⟨58828, by decide⟩,⟨58829, by decide⟩,⟨58830, by decide⟩,⟨58831, by decide⟩,⟨58832, by decide⟩,⟨58833, by decide⟩,⟨58834, by decide⟩,⟨58835, by decide⟩,⟨58836, by decide⟩,⟨58837, by decide⟩,⟨58838, by decide⟩,⟨58839, by decide⟩,⟨58840, by decide⟩,⟨58841, by decide⟩,⟨58842, by decide⟩]
def part4 : List (Fin 77381) := [⟨58843, by decide⟩,⟨58844, by decide⟩,⟨58845, by decide⟩,⟨58846, by decide⟩,⟨58847, by decide⟩,⟨58848, by decide⟩,⟨58849, by decide⟩,⟨58850, by decide⟩,⟨58851, by decide⟩,⟨58852, by decide⟩,⟨58853, by decide⟩,⟨58854, by decide⟩,⟨58855, by decide⟩,⟨58856, by decide⟩,⟨58857, by decide⟩,⟨58858, by decide⟩]
def part5 : List (Fin 77381) := [⟨58859, by decide⟩,⟨58860, by decide⟩,⟨58861, by decide⟩,⟨58862, by decide⟩,⟨58863, by decide⟩,⟨58864, by decide⟩,⟨58865, by decide⟩,⟨58866, by decide⟩,⟨58867, by decide⟩,⟨58868, by decide⟩,⟨58869, by decide⟩,⟨58870, by decide⟩,⟨58871, by decide⟩,⟨58872, by decide⟩,⟨58873, by decide⟩,⟨58874, by decide⟩]
def part6 : List (Fin 77381) := [⟨58875, by decide⟩,⟨58876, by decide⟩,⟨58877, by decide⟩,⟨58878, by decide⟩,⟨58879, by decide⟩,⟨58880, by decide⟩,⟨58881, by decide⟩,⟨58882, by decide⟩,⟨58883, by decide⟩,⟨58884, by decide⟩,⟨58885, by decide⟩,⟨58886, by decide⟩,⟨58887, by decide⟩,⟨58888, by decide⟩,⟨58889, by decide⟩,⟨58890, by decide⟩]
def part7 : List (Fin 77381) := [⟨58891, by decide⟩,⟨58892, by decide⟩,⟨58893, by decide⟩,⟨58894, by decide⟩,⟨58895, by decide⟩,⟨58896, by decide⟩,⟨58897, by decide⟩,⟨58898, by decide⟩,⟨58899, by decide⟩,⟨58900, by decide⟩,⟨58901, by decide⟩,⟨58902, by decide⟩,⟨58903, by decide⟩,⟨58904, by decide⟩,⟨58905, by decide⟩,⟨58906, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58779 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58779 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58779
