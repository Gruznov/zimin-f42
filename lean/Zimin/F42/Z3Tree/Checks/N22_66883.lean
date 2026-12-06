import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66883`: IDs 66883 … 67010

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66883 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66883
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66883, by decide⟩,⟨66884, by decide⟩,⟨66885, by decide⟩,⟨66886, by decide⟩,⟨66887, by decide⟩,⟨66888, by decide⟩,⟨66889, by decide⟩,⟨66890, by decide⟩,⟨66891, by decide⟩,⟨66892, by decide⟩,⟨66893, by decide⟩,⟨66894, by decide⟩,⟨66895, by decide⟩,⟨66896, by decide⟩,⟨66897, by decide⟩,⟨66898, by decide⟩]
def part1 : List (Fin 77381) := [⟨66899, by decide⟩,⟨66900, by decide⟩,⟨66901, by decide⟩,⟨66902, by decide⟩,⟨66903, by decide⟩,⟨66904, by decide⟩,⟨66905, by decide⟩,⟨66906, by decide⟩,⟨66907, by decide⟩,⟨66908, by decide⟩,⟨66909, by decide⟩,⟨66910, by decide⟩,⟨66911, by decide⟩,⟨66912, by decide⟩,⟨66913, by decide⟩,⟨66914, by decide⟩]
def part2 : List (Fin 77381) := [⟨66915, by decide⟩,⟨66916, by decide⟩,⟨66917, by decide⟩,⟨66918, by decide⟩,⟨66919, by decide⟩,⟨66920, by decide⟩,⟨66921, by decide⟩,⟨66922, by decide⟩,⟨66923, by decide⟩,⟨66924, by decide⟩,⟨66925, by decide⟩,⟨66926, by decide⟩,⟨66927, by decide⟩,⟨66928, by decide⟩,⟨66929, by decide⟩,⟨66930, by decide⟩]
def part3 : List (Fin 77381) := [⟨66931, by decide⟩,⟨66932, by decide⟩,⟨66933, by decide⟩,⟨66934, by decide⟩,⟨66935, by decide⟩,⟨66936, by decide⟩,⟨66937, by decide⟩,⟨66938, by decide⟩,⟨66939, by decide⟩,⟨66940, by decide⟩,⟨66941, by decide⟩,⟨66942, by decide⟩,⟨66943, by decide⟩,⟨66944, by decide⟩,⟨66945, by decide⟩,⟨66946, by decide⟩]
def part4 : List (Fin 77381) := [⟨66947, by decide⟩,⟨66948, by decide⟩,⟨66949, by decide⟩,⟨66950, by decide⟩,⟨66951, by decide⟩,⟨66952, by decide⟩,⟨66953, by decide⟩,⟨66954, by decide⟩,⟨66955, by decide⟩,⟨66956, by decide⟩,⟨66957, by decide⟩,⟨66958, by decide⟩,⟨66959, by decide⟩,⟨66960, by decide⟩,⟨66961, by decide⟩,⟨66962, by decide⟩]
def part5 : List (Fin 77381) := [⟨66963, by decide⟩,⟨66964, by decide⟩,⟨66965, by decide⟩,⟨66966, by decide⟩,⟨66967, by decide⟩,⟨66968, by decide⟩,⟨66969, by decide⟩,⟨66970, by decide⟩,⟨66971, by decide⟩,⟨66972, by decide⟩,⟨66973, by decide⟩,⟨66974, by decide⟩,⟨66975, by decide⟩,⟨66976, by decide⟩,⟨66977, by decide⟩,⟨66978, by decide⟩]
def part6 : List (Fin 77381) := [⟨66979, by decide⟩,⟨66980, by decide⟩,⟨66981, by decide⟩,⟨66982, by decide⟩,⟨66983, by decide⟩,⟨66984, by decide⟩,⟨66985, by decide⟩,⟨66986, by decide⟩,⟨66987, by decide⟩,⟨66988, by decide⟩,⟨66989, by decide⟩,⟨66990, by decide⟩,⟨66991, by decide⟩,⟨66992, by decide⟩,⟨66993, by decide⟩,⟨66994, by decide⟩]
def part7 : List (Fin 77381) := [⟨66995, by decide⟩,⟨66996, by decide⟩,⟨66997, by decide⟩,⟨66998, by decide⟩,⟨66999, by decide⟩,⟨67000, by decide⟩,⟨67001, by decide⟩,⟨67002, by decide⟩,⟨67003, by decide⟩,⟨67004, by decide⟩,⟨67005, by decide⟩,⟨67006, by decide⟩,⟨67007, by decide⟩,⟨67008, by decide⟩,⟨67009, by decide⟩,⟨67010, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66883 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66883 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66883
