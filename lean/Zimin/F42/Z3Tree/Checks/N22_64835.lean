import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64835`: IDs 64835 … 64962

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64835 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64835
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64835, by decide⟩,⟨64836, by decide⟩,⟨64837, by decide⟩,⟨64838, by decide⟩,⟨64839, by decide⟩,⟨64840, by decide⟩,⟨64841, by decide⟩,⟨64842, by decide⟩,⟨64843, by decide⟩,⟨64844, by decide⟩,⟨64845, by decide⟩,⟨64846, by decide⟩,⟨64847, by decide⟩,⟨64848, by decide⟩,⟨64849, by decide⟩,⟨64850, by decide⟩]
def part1 : List (Fin 77381) := [⟨64851, by decide⟩,⟨64852, by decide⟩,⟨64853, by decide⟩,⟨64854, by decide⟩,⟨64855, by decide⟩,⟨64856, by decide⟩,⟨64857, by decide⟩,⟨64858, by decide⟩,⟨64859, by decide⟩,⟨64860, by decide⟩,⟨64861, by decide⟩,⟨64862, by decide⟩,⟨64863, by decide⟩,⟨64864, by decide⟩,⟨64865, by decide⟩,⟨64866, by decide⟩]
def part2 : List (Fin 77381) := [⟨64867, by decide⟩,⟨64868, by decide⟩,⟨64869, by decide⟩,⟨64870, by decide⟩,⟨64871, by decide⟩,⟨64872, by decide⟩,⟨64873, by decide⟩,⟨64874, by decide⟩,⟨64875, by decide⟩,⟨64876, by decide⟩,⟨64877, by decide⟩,⟨64878, by decide⟩,⟨64879, by decide⟩,⟨64880, by decide⟩,⟨64881, by decide⟩,⟨64882, by decide⟩]
def part3 : List (Fin 77381) := [⟨64883, by decide⟩,⟨64884, by decide⟩,⟨64885, by decide⟩,⟨64886, by decide⟩,⟨64887, by decide⟩,⟨64888, by decide⟩,⟨64889, by decide⟩,⟨64890, by decide⟩,⟨64891, by decide⟩,⟨64892, by decide⟩,⟨64893, by decide⟩,⟨64894, by decide⟩,⟨64895, by decide⟩,⟨64896, by decide⟩,⟨64897, by decide⟩,⟨64898, by decide⟩]
def part4 : List (Fin 77381) := [⟨64899, by decide⟩,⟨64900, by decide⟩,⟨64901, by decide⟩,⟨64902, by decide⟩,⟨64903, by decide⟩,⟨64904, by decide⟩,⟨64905, by decide⟩,⟨64906, by decide⟩,⟨64907, by decide⟩,⟨64908, by decide⟩,⟨64909, by decide⟩,⟨64910, by decide⟩,⟨64911, by decide⟩,⟨64912, by decide⟩,⟨64913, by decide⟩,⟨64914, by decide⟩]
def part5 : List (Fin 77381) := [⟨64915, by decide⟩,⟨64916, by decide⟩,⟨64917, by decide⟩,⟨64918, by decide⟩,⟨64919, by decide⟩,⟨64920, by decide⟩,⟨64921, by decide⟩,⟨64922, by decide⟩,⟨64923, by decide⟩,⟨64924, by decide⟩,⟨64925, by decide⟩,⟨64926, by decide⟩,⟨64927, by decide⟩,⟨64928, by decide⟩,⟨64929, by decide⟩,⟨64930, by decide⟩]
def part6 : List (Fin 77381) := [⟨64931, by decide⟩,⟨64932, by decide⟩,⟨64933, by decide⟩,⟨64934, by decide⟩,⟨64935, by decide⟩,⟨64936, by decide⟩,⟨64937, by decide⟩,⟨64938, by decide⟩,⟨64939, by decide⟩,⟨64940, by decide⟩,⟨64941, by decide⟩,⟨64942, by decide⟩,⟨64943, by decide⟩,⟨64944, by decide⟩,⟨64945, by decide⟩,⟨64946, by decide⟩]
def part7 : List (Fin 77381) := [⟨64947, by decide⟩,⟨64948, by decide⟩,⟨64949, by decide⟩,⟨64950, by decide⟩,⟨64951, by decide⟩,⟨64952, by decide⟩,⟨64953, by decide⟩,⟨64954, by decide⟩,⟨64955, by decide⟩,⟨64956, by decide⟩,⟨64957, by decide⟩,⟨64958, by decide⟩,⟨64959, by decide⟩,⟨64960, by decide⟩,⟨64961, by decide⟩,⟨64962, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64835 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64835 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64835
