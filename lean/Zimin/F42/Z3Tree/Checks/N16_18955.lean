import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18955`: IDs 18955 … 19082

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18955 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18955
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18955, by decide⟩,⟨18956, by decide⟩,⟨18957, by decide⟩,⟨18958, by decide⟩,⟨18959, by decide⟩,⟨18960, by decide⟩,⟨18961, by decide⟩,⟨18962, by decide⟩,⟨18963, by decide⟩,⟨18964, by decide⟩,⟨18965, by decide⟩,⟨18966, by decide⟩,⟨18967, by decide⟩,⟨18968, by decide⟩,⟨18969, by decide⟩,⟨18970, by decide⟩]
def part1 : List (Fin 77381) := [⟨18971, by decide⟩,⟨18972, by decide⟩,⟨18973, by decide⟩,⟨18974, by decide⟩,⟨18975, by decide⟩,⟨18976, by decide⟩,⟨18977, by decide⟩,⟨18978, by decide⟩,⟨18979, by decide⟩,⟨18980, by decide⟩,⟨18981, by decide⟩,⟨18982, by decide⟩,⟨18983, by decide⟩,⟨18984, by decide⟩,⟨18985, by decide⟩,⟨18986, by decide⟩]
def part2 : List (Fin 77381) := [⟨18987, by decide⟩,⟨18988, by decide⟩,⟨18989, by decide⟩,⟨18990, by decide⟩,⟨18991, by decide⟩,⟨18992, by decide⟩,⟨18993, by decide⟩,⟨18994, by decide⟩,⟨18995, by decide⟩,⟨18996, by decide⟩,⟨18997, by decide⟩,⟨18998, by decide⟩,⟨18999, by decide⟩,⟨19000, by decide⟩,⟨19001, by decide⟩,⟨19002, by decide⟩]
def part3 : List (Fin 77381) := [⟨19003, by decide⟩,⟨19004, by decide⟩,⟨19005, by decide⟩,⟨19006, by decide⟩,⟨19007, by decide⟩,⟨19008, by decide⟩,⟨19009, by decide⟩,⟨19010, by decide⟩,⟨19011, by decide⟩,⟨19012, by decide⟩,⟨19013, by decide⟩,⟨19014, by decide⟩,⟨19015, by decide⟩,⟨19016, by decide⟩,⟨19017, by decide⟩,⟨19018, by decide⟩]
def part4 : List (Fin 77381) := [⟨19019, by decide⟩,⟨19020, by decide⟩,⟨19021, by decide⟩,⟨19022, by decide⟩,⟨19023, by decide⟩,⟨19024, by decide⟩,⟨19025, by decide⟩,⟨19026, by decide⟩,⟨19027, by decide⟩,⟨19028, by decide⟩,⟨19029, by decide⟩,⟨19030, by decide⟩,⟨19031, by decide⟩,⟨19032, by decide⟩,⟨19033, by decide⟩,⟨19034, by decide⟩]
def part5 : List (Fin 77381) := [⟨19035, by decide⟩,⟨19036, by decide⟩,⟨19037, by decide⟩,⟨19038, by decide⟩,⟨19039, by decide⟩,⟨19040, by decide⟩,⟨19041, by decide⟩,⟨19042, by decide⟩,⟨19043, by decide⟩,⟨19044, by decide⟩,⟨19045, by decide⟩,⟨19046, by decide⟩,⟨19047, by decide⟩,⟨19048, by decide⟩,⟨19049, by decide⟩,⟨19050, by decide⟩]
def part6 : List (Fin 77381) := [⟨19051, by decide⟩,⟨19052, by decide⟩,⟨19053, by decide⟩,⟨19054, by decide⟩,⟨19055, by decide⟩,⟨19056, by decide⟩,⟨19057, by decide⟩,⟨19058, by decide⟩,⟨19059, by decide⟩,⟨19060, by decide⟩,⟨19061, by decide⟩,⟨19062, by decide⟩,⟨19063, by decide⟩,⟨19064, by decide⟩,⟨19065, by decide⟩,⟨19066, by decide⟩]
def part7 : List (Fin 77381) := [⟨19067, by decide⟩,⟨19068, by decide⟩,⟨19069, by decide⟩,⟨19070, by decide⟩,⟨19071, by decide⟩,⟨19072, by decide⟩,⟨19073, by decide⟩,⟨19074, by decide⟩,⟨19075, by decide⟩,⟨19076, by decide⟩,⟨19077, by decide⟩,⟨19078, by decide⟩,⟨19079, by decide⟩,⟨19080, by decide⟩,⟨19081, by decide⟩,⟨19082, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18955 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18955 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18955
