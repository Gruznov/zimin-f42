import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74823`: IDs 74823 … 74950

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74823 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74823
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74823, by decide⟩,⟨74824, by decide⟩,⟨74825, by decide⟩,⟨74826, by decide⟩,⟨74827, by decide⟩,⟨74828, by decide⟩,⟨74829, by decide⟩,⟨74830, by decide⟩,⟨74831, by decide⟩,⟨74832, by decide⟩,⟨74833, by decide⟩,⟨74834, by decide⟩,⟨74835, by decide⟩,⟨74836, by decide⟩,⟨74837, by decide⟩,⟨74838, by decide⟩]
def part1 : List (Fin 77381) := [⟨74839, by decide⟩,⟨74840, by decide⟩,⟨74841, by decide⟩,⟨74842, by decide⟩,⟨74843, by decide⟩,⟨74844, by decide⟩,⟨74845, by decide⟩,⟨74846, by decide⟩,⟨74847, by decide⟩,⟨74848, by decide⟩,⟨74849, by decide⟩,⟨74850, by decide⟩,⟨74851, by decide⟩,⟨74852, by decide⟩,⟨74853, by decide⟩,⟨74854, by decide⟩]
def part2 : List (Fin 77381) := [⟨74855, by decide⟩,⟨74856, by decide⟩,⟨74857, by decide⟩,⟨74858, by decide⟩,⟨74859, by decide⟩,⟨74860, by decide⟩,⟨74861, by decide⟩,⟨74862, by decide⟩,⟨74863, by decide⟩,⟨74864, by decide⟩,⟨74865, by decide⟩,⟨74866, by decide⟩,⟨74867, by decide⟩,⟨74868, by decide⟩,⟨74869, by decide⟩,⟨74870, by decide⟩]
def part3 : List (Fin 77381) := [⟨74871, by decide⟩,⟨74872, by decide⟩,⟨74873, by decide⟩,⟨74874, by decide⟩,⟨74875, by decide⟩,⟨74876, by decide⟩,⟨74877, by decide⟩,⟨74878, by decide⟩,⟨74879, by decide⟩,⟨74880, by decide⟩,⟨74881, by decide⟩,⟨74882, by decide⟩,⟨74883, by decide⟩,⟨74884, by decide⟩,⟨74885, by decide⟩,⟨74886, by decide⟩]
def part4 : List (Fin 77381) := [⟨74887, by decide⟩,⟨74888, by decide⟩,⟨74889, by decide⟩,⟨74890, by decide⟩,⟨74891, by decide⟩,⟨74892, by decide⟩,⟨74893, by decide⟩,⟨74894, by decide⟩,⟨74895, by decide⟩,⟨74896, by decide⟩,⟨74897, by decide⟩,⟨74898, by decide⟩,⟨74899, by decide⟩,⟨74900, by decide⟩,⟨74901, by decide⟩,⟨74902, by decide⟩]
def part5 : List (Fin 77381) := [⟨74903, by decide⟩,⟨74904, by decide⟩,⟨74905, by decide⟩,⟨74906, by decide⟩,⟨74907, by decide⟩,⟨74908, by decide⟩,⟨74909, by decide⟩,⟨74910, by decide⟩,⟨74911, by decide⟩,⟨74912, by decide⟩,⟨74913, by decide⟩,⟨74914, by decide⟩,⟨74915, by decide⟩,⟨74916, by decide⟩,⟨74917, by decide⟩,⟨74918, by decide⟩]
def part6 : List (Fin 77381) := [⟨74919, by decide⟩,⟨74920, by decide⟩,⟨74921, by decide⟩,⟨74922, by decide⟩,⟨74923, by decide⟩,⟨74924, by decide⟩,⟨74925, by decide⟩,⟨74926, by decide⟩,⟨74927, by decide⟩,⟨74928, by decide⟩,⟨74929, by decide⟩,⟨74930, by decide⟩,⟨74931, by decide⟩,⟨74932, by decide⟩,⟨74933, by decide⟩,⟨74934, by decide⟩]
def part7 : List (Fin 77381) := [⟨74935, by decide⟩,⟨74936, by decide⟩,⟨74937, by decide⟩,⟨74938, by decide⟩,⟨74939, by decide⟩,⟨74940, by decide⟩,⟨74941, by decide⟩,⟨74942, by decide⟩,⟨74943, by decide⟩,⟨74944, by decide⟩,⟨74945, by decide⟩,⟨74946, by decide⟩,⟨74947, by decide⟩,⟨74948, by decide⟩,⟨74949, by decide⟩,⟨74950, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74823 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74823 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74823
