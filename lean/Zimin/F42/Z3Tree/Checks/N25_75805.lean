import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75805`: IDs 75805 … 75932

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75805 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75805
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75805, by decide⟩,⟨75806, by decide⟩,⟨75807, by decide⟩,⟨75808, by decide⟩,⟨75809, by decide⟩,⟨75810, by decide⟩,⟨75811, by decide⟩,⟨75812, by decide⟩,⟨75813, by decide⟩,⟨75814, by decide⟩,⟨75815, by decide⟩,⟨75816, by decide⟩,⟨75817, by decide⟩,⟨75818, by decide⟩,⟨75819, by decide⟩,⟨75820, by decide⟩]
def part1 : List (Fin 77381) := [⟨75821, by decide⟩,⟨75822, by decide⟩,⟨75823, by decide⟩,⟨75824, by decide⟩,⟨75825, by decide⟩,⟨75826, by decide⟩,⟨75827, by decide⟩,⟨75828, by decide⟩,⟨75829, by decide⟩,⟨75830, by decide⟩,⟨75831, by decide⟩,⟨75832, by decide⟩,⟨75833, by decide⟩,⟨75834, by decide⟩,⟨75835, by decide⟩,⟨75836, by decide⟩]
def part2 : List (Fin 77381) := [⟨75837, by decide⟩,⟨75838, by decide⟩,⟨75839, by decide⟩,⟨75840, by decide⟩,⟨75841, by decide⟩,⟨75842, by decide⟩,⟨75843, by decide⟩,⟨75844, by decide⟩,⟨75845, by decide⟩,⟨75846, by decide⟩,⟨75847, by decide⟩,⟨75848, by decide⟩,⟨75849, by decide⟩,⟨75850, by decide⟩,⟨75851, by decide⟩,⟨75852, by decide⟩]
def part3 : List (Fin 77381) := [⟨75853, by decide⟩,⟨75854, by decide⟩,⟨75855, by decide⟩,⟨75856, by decide⟩,⟨75857, by decide⟩,⟨75858, by decide⟩,⟨75859, by decide⟩,⟨75860, by decide⟩,⟨75861, by decide⟩,⟨75862, by decide⟩,⟨75863, by decide⟩,⟨75864, by decide⟩,⟨75865, by decide⟩,⟨75866, by decide⟩,⟨75867, by decide⟩,⟨75868, by decide⟩]
def part4 : List (Fin 77381) := [⟨75869, by decide⟩,⟨75870, by decide⟩,⟨75871, by decide⟩,⟨75872, by decide⟩,⟨75873, by decide⟩,⟨75874, by decide⟩,⟨75875, by decide⟩,⟨75876, by decide⟩,⟨75877, by decide⟩,⟨75878, by decide⟩,⟨75879, by decide⟩,⟨75880, by decide⟩,⟨75881, by decide⟩,⟨75882, by decide⟩,⟨75883, by decide⟩,⟨75884, by decide⟩]
def part5 : List (Fin 77381) := [⟨75885, by decide⟩,⟨75886, by decide⟩,⟨75887, by decide⟩,⟨75888, by decide⟩,⟨75889, by decide⟩,⟨75890, by decide⟩,⟨75891, by decide⟩,⟨75892, by decide⟩,⟨75893, by decide⟩,⟨75894, by decide⟩,⟨75895, by decide⟩,⟨75896, by decide⟩,⟨75897, by decide⟩,⟨75898, by decide⟩,⟨75899, by decide⟩,⟨75900, by decide⟩]
def part6 : List (Fin 77381) := [⟨75901, by decide⟩,⟨75902, by decide⟩,⟨75903, by decide⟩,⟨75904, by decide⟩,⟨75905, by decide⟩,⟨75906, by decide⟩,⟨75907, by decide⟩,⟨75908, by decide⟩,⟨75909, by decide⟩,⟨75910, by decide⟩,⟨75911, by decide⟩,⟨75912, by decide⟩,⟨75913, by decide⟩,⟨75914, by decide⟩,⟨75915, by decide⟩,⟨75916, by decide⟩]
def part7 : List (Fin 77381) := [⟨75917, by decide⟩,⟨75918, by decide⟩,⟨75919, by decide⟩,⟨75920, by decide⟩,⟨75921, by decide⟩,⟨75922, by decide⟩,⟨75923, by decide⟩,⟨75924, by decide⟩,⟨75925, by decide⟩,⟨75926, by decide⟩,⟨75927, by decide⟩,⟨75928, by decide⟩,⟨75929, by decide⟩,⟨75930, by decide⟩,⟨75931, by decide⟩,⟨75932, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75805 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75805 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75805
