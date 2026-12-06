import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16779`: IDs 16779 … 16906

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16779 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16779
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16779, by decide⟩,⟨16780, by decide⟩,⟨16781, by decide⟩,⟨16782, by decide⟩,⟨16783, by decide⟩,⟨16784, by decide⟩,⟨16785, by decide⟩,⟨16786, by decide⟩,⟨16787, by decide⟩,⟨16788, by decide⟩,⟨16789, by decide⟩,⟨16790, by decide⟩,⟨16791, by decide⟩,⟨16792, by decide⟩,⟨16793, by decide⟩,⟨16794, by decide⟩]
def part1 : List (Fin 77381) := [⟨16795, by decide⟩,⟨16796, by decide⟩,⟨16797, by decide⟩,⟨16798, by decide⟩,⟨16799, by decide⟩,⟨16800, by decide⟩,⟨16801, by decide⟩,⟨16802, by decide⟩,⟨16803, by decide⟩,⟨16804, by decide⟩,⟨16805, by decide⟩,⟨16806, by decide⟩,⟨16807, by decide⟩,⟨16808, by decide⟩,⟨16809, by decide⟩,⟨16810, by decide⟩]
def part2 : List (Fin 77381) := [⟨16811, by decide⟩,⟨16812, by decide⟩,⟨16813, by decide⟩,⟨16814, by decide⟩,⟨16815, by decide⟩,⟨16816, by decide⟩,⟨16817, by decide⟩,⟨16818, by decide⟩,⟨16819, by decide⟩,⟨16820, by decide⟩,⟨16821, by decide⟩,⟨16822, by decide⟩,⟨16823, by decide⟩,⟨16824, by decide⟩,⟨16825, by decide⟩,⟨16826, by decide⟩]
def part3 : List (Fin 77381) := [⟨16827, by decide⟩,⟨16828, by decide⟩,⟨16829, by decide⟩,⟨16830, by decide⟩,⟨16831, by decide⟩,⟨16832, by decide⟩,⟨16833, by decide⟩,⟨16834, by decide⟩,⟨16835, by decide⟩,⟨16836, by decide⟩,⟨16837, by decide⟩,⟨16838, by decide⟩,⟨16839, by decide⟩,⟨16840, by decide⟩,⟨16841, by decide⟩,⟨16842, by decide⟩]
def part4 : List (Fin 77381) := [⟨16843, by decide⟩,⟨16844, by decide⟩,⟨16845, by decide⟩,⟨16846, by decide⟩,⟨16847, by decide⟩,⟨16848, by decide⟩,⟨16849, by decide⟩,⟨16850, by decide⟩,⟨16851, by decide⟩,⟨16852, by decide⟩,⟨16853, by decide⟩,⟨16854, by decide⟩,⟨16855, by decide⟩,⟨16856, by decide⟩,⟨16857, by decide⟩,⟨16858, by decide⟩]
def part5 : List (Fin 77381) := [⟨16859, by decide⟩,⟨16860, by decide⟩,⟨16861, by decide⟩,⟨16862, by decide⟩,⟨16863, by decide⟩,⟨16864, by decide⟩,⟨16865, by decide⟩,⟨16866, by decide⟩,⟨16867, by decide⟩,⟨16868, by decide⟩,⟨16869, by decide⟩,⟨16870, by decide⟩,⟨16871, by decide⟩,⟨16872, by decide⟩,⟨16873, by decide⟩,⟨16874, by decide⟩]
def part6 : List (Fin 77381) := [⟨16875, by decide⟩,⟨16876, by decide⟩,⟨16877, by decide⟩,⟨16878, by decide⟩,⟨16879, by decide⟩,⟨16880, by decide⟩,⟨16881, by decide⟩,⟨16882, by decide⟩,⟨16883, by decide⟩,⟨16884, by decide⟩,⟨16885, by decide⟩,⟨16886, by decide⟩,⟨16887, by decide⟩,⟨16888, by decide⟩,⟨16889, by decide⟩,⟨16890, by decide⟩]
def part7 : List (Fin 77381) := [⟨16891, by decide⟩,⟨16892, by decide⟩,⟨16893, by decide⟩,⟨16894, by decide⟩,⟨16895, by decide⟩,⟨16896, by decide⟩,⟨16897, by decide⟩,⟨16898, by decide⟩,⟨16899, by decide⟩,⟨16900, by decide⟩,⟨16901, by decide⟩,⟨16902, by decide⟩,⟨16903, by decide⟩,⟨16904, by decide⟩,⟨16905, by decide⟩,⟨16906, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16779 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16779 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16779
