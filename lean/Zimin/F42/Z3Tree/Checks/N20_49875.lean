import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49875`: IDs 49875 … 50002

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49875 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49875
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49875, by decide⟩,⟨49876, by decide⟩,⟨49877, by decide⟩,⟨49878, by decide⟩,⟨49879, by decide⟩,⟨49880, by decide⟩,⟨49881, by decide⟩,⟨49882, by decide⟩,⟨49883, by decide⟩,⟨49884, by decide⟩,⟨49885, by decide⟩,⟨49886, by decide⟩,⟨49887, by decide⟩,⟨49888, by decide⟩,⟨49889, by decide⟩,⟨49890, by decide⟩]
def part1 : List (Fin 77381) := [⟨49891, by decide⟩,⟨49892, by decide⟩,⟨49893, by decide⟩,⟨49894, by decide⟩,⟨49895, by decide⟩,⟨49896, by decide⟩,⟨49897, by decide⟩,⟨49898, by decide⟩,⟨49899, by decide⟩,⟨49900, by decide⟩,⟨49901, by decide⟩,⟨49902, by decide⟩,⟨49903, by decide⟩,⟨49904, by decide⟩,⟨49905, by decide⟩,⟨49906, by decide⟩]
def part2 : List (Fin 77381) := [⟨49907, by decide⟩,⟨49908, by decide⟩,⟨49909, by decide⟩,⟨49910, by decide⟩,⟨49911, by decide⟩,⟨49912, by decide⟩,⟨49913, by decide⟩,⟨49914, by decide⟩,⟨49915, by decide⟩,⟨49916, by decide⟩,⟨49917, by decide⟩,⟨49918, by decide⟩,⟨49919, by decide⟩,⟨49920, by decide⟩,⟨49921, by decide⟩,⟨49922, by decide⟩]
def part3 : List (Fin 77381) := [⟨49923, by decide⟩,⟨49924, by decide⟩,⟨49925, by decide⟩,⟨49926, by decide⟩,⟨49927, by decide⟩,⟨49928, by decide⟩,⟨49929, by decide⟩,⟨49930, by decide⟩,⟨49931, by decide⟩,⟨49932, by decide⟩,⟨49933, by decide⟩,⟨49934, by decide⟩,⟨49935, by decide⟩,⟨49936, by decide⟩,⟨49937, by decide⟩,⟨49938, by decide⟩]
def part4 : List (Fin 77381) := [⟨49939, by decide⟩,⟨49940, by decide⟩,⟨49941, by decide⟩,⟨49942, by decide⟩,⟨49943, by decide⟩,⟨49944, by decide⟩,⟨49945, by decide⟩,⟨49946, by decide⟩,⟨49947, by decide⟩,⟨49948, by decide⟩,⟨49949, by decide⟩,⟨49950, by decide⟩,⟨49951, by decide⟩,⟨49952, by decide⟩,⟨49953, by decide⟩,⟨49954, by decide⟩]
def part5 : List (Fin 77381) := [⟨49955, by decide⟩,⟨49956, by decide⟩,⟨49957, by decide⟩,⟨49958, by decide⟩,⟨49959, by decide⟩,⟨49960, by decide⟩,⟨49961, by decide⟩,⟨49962, by decide⟩,⟨49963, by decide⟩,⟨49964, by decide⟩,⟨49965, by decide⟩,⟨49966, by decide⟩,⟨49967, by decide⟩,⟨49968, by decide⟩,⟨49969, by decide⟩,⟨49970, by decide⟩]
def part6 : List (Fin 77381) := [⟨49971, by decide⟩,⟨49972, by decide⟩,⟨49973, by decide⟩,⟨49974, by decide⟩,⟨49975, by decide⟩,⟨49976, by decide⟩,⟨49977, by decide⟩,⟨49978, by decide⟩,⟨49979, by decide⟩,⟨49980, by decide⟩,⟨49981, by decide⟩,⟨49982, by decide⟩,⟨49983, by decide⟩,⟨49984, by decide⟩,⟨49985, by decide⟩,⟨49986, by decide⟩]
def part7 : List (Fin 77381) := [⟨49987, by decide⟩,⟨49988, by decide⟩,⟨49989, by decide⟩,⟨49990, by decide⟩,⟨49991, by decide⟩,⟨49992, by decide⟩,⟨49993, by decide⟩,⟨49994, by decide⟩,⟨49995, by decide⟩,⟨49996, by decide⟩,⟨49997, by decide⟩,⟨49998, by decide⟩,⟨49999, by decide⟩,⟨50000, by decide⟩,⟨50001, by decide⟩,⟨50002, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49875 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49875 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49875
