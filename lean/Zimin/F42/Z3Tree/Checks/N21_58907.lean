import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58907`: IDs 58907 … 59034

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58907 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58907
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58907, by decide⟩,⟨58908, by decide⟩,⟨58909, by decide⟩,⟨58910, by decide⟩,⟨58911, by decide⟩,⟨58912, by decide⟩,⟨58913, by decide⟩,⟨58914, by decide⟩,⟨58915, by decide⟩,⟨58916, by decide⟩,⟨58917, by decide⟩,⟨58918, by decide⟩,⟨58919, by decide⟩,⟨58920, by decide⟩,⟨58921, by decide⟩,⟨58922, by decide⟩]
def part1 : List (Fin 77381) := [⟨58923, by decide⟩,⟨58924, by decide⟩,⟨58925, by decide⟩,⟨58926, by decide⟩,⟨58927, by decide⟩,⟨58928, by decide⟩,⟨58929, by decide⟩,⟨58930, by decide⟩,⟨58931, by decide⟩,⟨58932, by decide⟩,⟨58933, by decide⟩,⟨58934, by decide⟩,⟨58935, by decide⟩,⟨58936, by decide⟩,⟨58937, by decide⟩,⟨58938, by decide⟩]
def part2 : List (Fin 77381) := [⟨58939, by decide⟩,⟨58940, by decide⟩,⟨58941, by decide⟩,⟨58942, by decide⟩,⟨58943, by decide⟩,⟨58944, by decide⟩,⟨58945, by decide⟩,⟨58946, by decide⟩,⟨58947, by decide⟩,⟨58948, by decide⟩,⟨58949, by decide⟩,⟨58950, by decide⟩,⟨58951, by decide⟩,⟨58952, by decide⟩,⟨58953, by decide⟩,⟨58954, by decide⟩]
def part3 : List (Fin 77381) := [⟨58955, by decide⟩,⟨58956, by decide⟩,⟨58957, by decide⟩,⟨58958, by decide⟩,⟨58959, by decide⟩,⟨58960, by decide⟩,⟨58961, by decide⟩,⟨58962, by decide⟩,⟨58963, by decide⟩,⟨58964, by decide⟩,⟨58965, by decide⟩,⟨58966, by decide⟩,⟨58967, by decide⟩,⟨58968, by decide⟩,⟨58969, by decide⟩,⟨58970, by decide⟩]
def part4 : List (Fin 77381) := [⟨58971, by decide⟩,⟨58972, by decide⟩,⟨58973, by decide⟩,⟨58974, by decide⟩,⟨58975, by decide⟩,⟨58976, by decide⟩,⟨58977, by decide⟩,⟨58978, by decide⟩,⟨58979, by decide⟩,⟨58980, by decide⟩,⟨58981, by decide⟩,⟨58982, by decide⟩,⟨58983, by decide⟩,⟨58984, by decide⟩,⟨58985, by decide⟩,⟨58986, by decide⟩]
def part5 : List (Fin 77381) := [⟨58987, by decide⟩,⟨58988, by decide⟩,⟨58989, by decide⟩,⟨58990, by decide⟩,⟨58991, by decide⟩,⟨58992, by decide⟩,⟨58993, by decide⟩,⟨58994, by decide⟩,⟨58995, by decide⟩,⟨58996, by decide⟩,⟨58997, by decide⟩,⟨58998, by decide⟩,⟨58999, by decide⟩,⟨59000, by decide⟩,⟨59001, by decide⟩,⟨59002, by decide⟩]
def part6 : List (Fin 77381) := [⟨59003, by decide⟩,⟨59004, by decide⟩,⟨59005, by decide⟩,⟨59006, by decide⟩,⟨59007, by decide⟩,⟨59008, by decide⟩,⟨59009, by decide⟩,⟨59010, by decide⟩,⟨59011, by decide⟩,⟨59012, by decide⟩,⟨59013, by decide⟩,⟨59014, by decide⟩,⟨59015, by decide⟩,⟨59016, by decide⟩,⟨59017, by decide⟩,⟨59018, by decide⟩]
def part7 : List (Fin 77381) := [⟨59019, by decide⟩,⟨59020, by decide⟩,⟨59021, by decide⟩,⟨59022, by decide⟩,⟨59023, by decide⟩,⟨59024, by decide⟩,⟨59025, by decide⟩,⟨59026, by decide⟩,⟨59027, by decide⟩,⟨59028, by decide⟩,⟨59029, by decide⟩,⟨59030, by decide⟩,⟨59031, by decide⟩,⟨59032, by decide⟩,⟨59033, by decide⟩,⟨59034, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58907 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58907 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58907
