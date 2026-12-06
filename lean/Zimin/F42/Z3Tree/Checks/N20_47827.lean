import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47827`: IDs 47827 … 47954

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47827 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47827
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47827, by decide⟩,⟨47828, by decide⟩,⟨47829, by decide⟩,⟨47830, by decide⟩,⟨47831, by decide⟩,⟨47832, by decide⟩,⟨47833, by decide⟩,⟨47834, by decide⟩,⟨47835, by decide⟩,⟨47836, by decide⟩,⟨47837, by decide⟩,⟨47838, by decide⟩,⟨47839, by decide⟩,⟨47840, by decide⟩,⟨47841, by decide⟩,⟨47842, by decide⟩]
def part1 : List (Fin 77381) := [⟨47843, by decide⟩,⟨47844, by decide⟩,⟨47845, by decide⟩,⟨47846, by decide⟩,⟨47847, by decide⟩,⟨47848, by decide⟩,⟨47849, by decide⟩,⟨47850, by decide⟩,⟨47851, by decide⟩,⟨47852, by decide⟩,⟨47853, by decide⟩,⟨47854, by decide⟩,⟨47855, by decide⟩,⟨47856, by decide⟩,⟨47857, by decide⟩,⟨47858, by decide⟩]
def part2 : List (Fin 77381) := [⟨47859, by decide⟩,⟨47860, by decide⟩,⟨47861, by decide⟩,⟨47862, by decide⟩,⟨47863, by decide⟩,⟨47864, by decide⟩,⟨47865, by decide⟩,⟨47866, by decide⟩,⟨47867, by decide⟩,⟨47868, by decide⟩,⟨47869, by decide⟩,⟨47870, by decide⟩,⟨47871, by decide⟩,⟨47872, by decide⟩,⟨47873, by decide⟩,⟨47874, by decide⟩]
def part3 : List (Fin 77381) := [⟨47875, by decide⟩,⟨47876, by decide⟩,⟨47877, by decide⟩,⟨47878, by decide⟩,⟨47879, by decide⟩,⟨47880, by decide⟩,⟨47881, by decide⟩,⟨47882, by decide⟩,⟨47883, by decide⟩,⟨47884, by decide⟩,⟨47885, by decide⟩,⟨47886, by decide⟩,⟨47887, by decide⟩,⟨47888, by decide⟩,⟨47889, by decide⟩,⟨47890, by decide⟩]
def part4 : List (Fin 77381) := [⟨47891, by decide⟩,⟨47892, by decide⟩,⟨47893, by decide⟩,⟨47894, by decide⟩,⟨47895, by decide⟩,⟨47896, by decide⟩,⟨47897, by decide⟩,⟨47898, by decide⟩,⟨47899, by decide⟩,⟨47900, by decide⟩,⟨47901, by decide⟩,⟨47902, by decide⟩,⟨47903, by decide⟩,⟨47904, by decide⟩,⟨47905, by decide⟩,⟨47906, by decide⟩]
def part5 : List (Fin 77381) := [⟨47907, by decide⟩,⟨47908, by decide⟩,⟨47909, by decide⟩,⟨47910, by decide⟩,⟨47911, by decide⟩,⟨47912, by decide⟩,⟨47913, by decide⟩,⟨47914, by decide⟩,⟨47915, by decide⟩,⟨47916, by decide⟩,⟨47917, by decide⟩,⟨47918, by decide⟩,⟨47919, by decide⟩,⟨47920, by decide⟩,⟨47921, by decide⟩,⟨47922, by decide⟩]
def part6 : List (Fin 77381) := [⟨47923, by decide⟩,⟨47924, by decide⟩,⟨47925, by decide⟩,⟨47926, by decide⟩,⟨47927, by decide⟩,⟨47928, by decide⟩,⟨47929, by decide⟩,⟨47930, by decide⟩,⟨47931, by decide⟩,⟨47932, by decide⟩,⟨47933, by decide⟩,⟨47934, by decide⟩,⟨47935, by decide⟩,⟨47936, by decide⟩,⟨47937, by decide⟩,⟨47938, by decide⟩]
def part7 : List (Fin 77381) := [⟨47939, by decide⟩,⟨47940, by decide⟩,⟨47941, by decide⟩,⟨47942, by decide⟩,⟨47943, by decide⟩,⟨47944, by decide⟩,⟨47945, by decide⟩,⟨47946, by decide⟩,⟨47947, by decide⟩,⟨47948, by decide⟩,⟨47949, by decide⟩,⟨47950, by decide⟩,⟨47951, by decide⟩,⟨47952, by decide⟩,⟨47953, by decide⟩,⟨47954, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47827 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47827 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47827
