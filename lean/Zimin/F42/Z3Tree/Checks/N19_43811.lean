import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43811`: IDs 43811 … 43938

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43811 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43811
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43811, by decide⟩,⟨43812, by decide⟩,⟨43813, by decide⟩,⟨43814, by decide⟩,⟨43815, by decide⟩,⟨43816, by decide⟩,⟨43817, by decide⟩,⟨43818, by decide⟩,⟨43819, by decide⟩,⟨43820, by decide⟩,⟨43821, by decide⟩,⟨43822, by decide⟩,⟨43823, by decide⟩,⟨43824, by decide⟩,⟨43825, by decide⟩,⟨43826, by decide⟩]
def part1 : List (Fin 77381) := [⟨43827, by decide⟩,⟨43828, by decide⟩,⟨43829, by decide⟩,⟨43830, by decide⟩,⟨43831, by decide⟩,⟨43832, by decide⟩,⟨43833, by decide⟩,⟨43834, by decide⟩,⟨43835, by decide⟩,⟨43836, by decide⟩,⟨43837, by decide⟩,⟨43838, by decide⟩,⟨43839, by decide⟩,⟨43840, by decide⟩,⟨43841, by decide⟩,⟨43842, by decide⟩]
def part2 : List (Fin 77381) := [⟨43843, by decide⟩,⟨43844, by decide⟩,⟨43845, by decide⟩,⟨43846, by decide⟩,⟨43847, by decide⟩,⟨43848, by decide⟩,⟨43849, by decide⟩,⟨43850, by decide⟩,⟨43851, by decide⟩,⟨43852, by decide⟩,⟨43853, by decide⟩,⟨43854, by decide⟩,⟨43855, by decide⟩,⟨43856, by decide⟩,⟨43857, by decide⟩,⟨43858, by decide⟩]
def part3 : List (Fin 77381) := [⟨43859, by decide⟩,⟨43860, by decide⟩,⟨43861, by decide⟩,⟨43862, by decide⟩,⟨43863, by decide⟩,⟨43864, by decide⟩,⟨43865, by decide⟩,⟨43866, by decide⟩,⟨43867, by decide⟩,⟨43868, by decide⟩,⟨43869, by decide⟩,⟨43870, by decide⟩,⟨43871, by decide⟩,⟨43872, by decide⟩,⟨43873, by decide⟩,⟨43874, by decide⟩]
def part4 : List (Fin 77381) := [⟨43875, by decide⟩,⟨43876, by decide⟩,⟨43877, by decide⟩,⟨43878, by decide⟩,⟨43879, by decide⟩,⟨43880, by decide⟩,⟨43881, by decide⟩,⟨43882, by decide⟩,⟨43883, by decide⟩,⟨43884, by decide⟩,⟨43885, by decide⟩,⟨43886, by decide⟩,⟨43887, by decide⟩,⟨43888, by decide⟩,⟨43889, by decide⟩,⟨43890, by decide⟩]
def part5 : List (Fin 77381) := [⟨43891, by decide⟩,⟨43892, by decide⟩,⟨43893, by decide⟩,⟨43894, by decide⟩,⟨43895, by decide⟩,⟨43896, by decide⟩,⟨43897, by decide⟩,⟨43898, by decide⟩,⟨43899, by decide⟩,⟨43900, by decide⟩,⟨43901, by decide⟩,⟨43902, by decide⟩,⟨43903, by decide⟩,⟨43904, by decide⟩,⟨43905, by decide⟩,⟨43906, by decide⟩]
def part6 : List (Fin 77381) := [⟨43907, by decide⟩,⟨43908, by decide⟩,⟨43909, by decide⟩,⟨43910, by decide⟩,⟨43911, by decide⟩,⟨43912, by decide⟩,⟨43913, by decide⟩,⟨43914, by decide⟩,⟨43915, by decide⟩,⟨43916, by decide⟩,⟨43917, by decide⟩,⟨43918, by decide⟩,⟨43919, by decide⟩,⟨43920, by decide⟩,⟨43921, by decide⟩,⟨43922, by decide⟩]
def part7 : List (Fin 77381) := [⟨43923, by decide⟩,⟨43924, by decide⟩,⟨43925, by decide⟩,⟨43926, by decide⟩,⟨43927, by decide⟩,⟨43928, by decide⟩,⟨43929, by decide⟩,⟨43930, by decide⟩,⟨43931, by decide⟩,⟨43932, by decide⟩,⟨43933, by decide⟩,⟨43934, by decide⟩,⟨43935, by decide⟩,⟨43936, by decide⟩,⟨43937, by decide⟩,⟨43938, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43811 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43811 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43811
