import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50899`: IDs 50899 … 51026

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50899 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50899
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50899, by decide⟩,⟨50900, by decide⟩,⟨50901, by decide⟩,⟨50902, by decide⟩,⟨50903, by decide⟩,⟨50904, by decide⟩,⟨50905, by decide⟩,⟨50906, by decide⟩,⟨50907, by decide⟩,⟨50908, by decide⟩,⟨50909, by decide⟩,⟨50910, by decide⟩,⟨50911, by decide⟩,⟨50912, by decide⟩,⟨50913, by decide⟩,⟨50914, by decide⟩]
def part1 : List (Fin 77381) := [⟨50915, by decide⟩,⟨50916, by decide⟩,⟨50917, by decide⟩,⟨50918, by decide⟩,⟨50919, by decide⟩,⟨50920, by decide⟩,⟨50921, by decide⟩,⟨50922, by decide⟩,⟨50923, by decide⟩,⟨50924, by decide⟩,⟨50925, by decide⟩,⟨50926, by decide⟩,⟨50927, by decide⟩,⟨50928, by decide⟩,⟨50929, by decide⟩,⟨50930, by decide⟩]
def part2 : List (Fin 77381) := [⟨50931, by decide⟩,⟨50932, by decide⟩,⟨50933, by decide⟩,⟨50934, by decide⟩,⟨50935, by decide⟩,⟨50936, by decide⟩,⟨50937, by decide⟩,⟨50938, by decide⟩,⟨50939, by decide⟩,⟨50940, by decide⟩,⟨50941, by decide⟩,⟨50942, by decide⟩,⟨50943, by decide⟩,⟨50944, by decide⟩,⟨50945, by decide⟩,⟨50946, by decide⟩]
def part3 : List (Fin 77381) := [⟨50947, by decide⟩,⟨50948, by decide⟩,⟨50949, by decide⟩,⟨50950, by decide⟩,⟨50951, by decide⟩,⟨50952, by decide⟩,⟨50953, by decide⟩,⟨50954, by decide⟩,⟨50955, by decide⟩,⟨50956, by decide⟩,⟨50957, by decide⟩,⟨50958, by decide⟩,⟨50959, by decide⟩,⟨50960, by decide⟩,⟨50961, by decide⟩,⟨50962, by decide⟩]
def part4 : List (Fin 77381) := [⟨50963, by decide⟩,⟨50964, by decide⟩,⟨50965, by decide⟩,⟨50966, by decide⟩,⟨50967, by decide⟩,⟨50968, by decide⟩,⟨50969, by decide⟩,⟨50970, by decide⟩,⟨50971, by decide⟩,⟨50972, by decide⟩,⟨50973, by decide⟩,⟨50974, by decide⟩,⟨50975, by decide⟩,⟨50976, by decide⟩,⟨50977, by decide⟩,⟨50978, by decide⟩]
def part5 : List (Fin 77381) := [⟨50979, by decide⟩,⟨50980, by decide⟩,⟨50981, by decide⟩,⟨50982, by decide⟩,⟨50983, by decide⟩,⟨50984, by decide⟩,⟨50985, by decide⟩,⟨50986, by decide⟩,⟨50987, by decide⟩,⟨50988, by decide⟩,⟨50989, by decide⟩,⟨50990, by decide⟩,⟨50991, by decide⟩,⟨50992, by decide⟩,⟨50993, by decide⟩,⟨50994, by decide⟩]
def part6 : List (Fin 77381) := [⟨50995, by decide⟩,⟨50996, by decide⟩,⟨50997, by decide⟩,⟨50998, by decide⟩,⟨50999, by decide⟩,⟨51000, by decide⟩,⟨51001, by decide⟩,⟨51002, by decide⟩,⟨51003, by decide⟩,⟨51004, by decide⟩,⟨51005, by decide⟩,⟨51006, by decide⟩,⟨51007, by decide⟩,⟨51008, by decide⟩,⟨51009, by decide⟩,⟨51010, by decide⟩]
def part7 : List (Fin 77381) := [⟨51011, by decide⟩,⟨51012, by decide⟩,⟨51013, by decide⟩,⟨51014, by decide⟩,⟨51015, by decide⟩,⟨51016, by decide⟩,⟨51017, by decide⟩,⟨51018, by decide⟩,⟨51019, by decide⟩,⟨51020, by decide⟩,⟨51021, by decide⟩,⟨51022, by decide⟩,⟨51023, by decide⟩,⟨51024, by decide⟩,⟨51025, by decide⟩,⟨51026, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50899 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50899 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50899
