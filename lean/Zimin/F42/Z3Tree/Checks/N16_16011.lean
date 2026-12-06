import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16011`: IDs 16011 … 16138

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16011 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16011
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16011, by decide⟩,⟨16012, by decide⟩,⟨16013, by decide⟩,⟨16014, by decide⟩,⟨16015, by decide⟩,⟨16016, by decide⟩,⟨16017, by decide⟩,⟨16018, by decide⟩,⟨16019, by decide⟩,⟨16020, by decide⟩,⟨16021, by decide⟩,⟨16022, by decide⟩,⟨16023, by decide⟩,⟨16024, by decide⟩,⟨16025, by decide⟩,⟨16026, by decide⟩]
def part1 : List (Fin 77381) := [⟨16027, by decide⟩,⟨16028, by decide⟩,⟨16029, by decide⟩,⟨16030, by decide⟩,⟨16031, by decide⟩,⟨16032, by decide⟩,⟨16033, by decide⟩,⟨16034, by decide⟩,⟨16035, by decide⟩,⟨16036, by decide⟩,⟨16037, by decide⟩,⟨16038, by decide⟩,⟨16039, by decide⟩,⟨16040, by decide⟩,⟨16041, by decide⟩,⟨16042, by decide⟩]
def part2 : List (Fin 77381) := [⟨16043, by decide⟩,⟨16044, by decide⟩,⟨16045, by decide⟩,⟨16046, by decide⟩,⟨16047, by decide⟩,⟨16048, by decide⟩,⟨16049, by decide⟩,⟨16050, by decide⟩,⟨16051, by decide⟩,⟨16052, by decide⟩,⟨16053, by decide⟩,⟨16054, by decide⟩,⟨16055, by decide⟩,⟨16056, by decide⟩,⟨16057, by decide⟩,⟨16058, by decide⟩]
def part3 : List (Fin 77381) := [⟨16059, by decide⟩,⟨16060, by decide⟩,⟨16061, by decide⟩,⟨16062, by decide⟩,⟨16063, by decide⟩,⟨16064, by decide⟩,⟨16065, by decide⟩,⟨16066, by decide⟩,⟨16067, by decide⟩,⟨16068, by decide⟩,⟨16069, by decide⟩,⟨16070, by decide⟩,⟨16071, by decide⟩,⟨16072, by decide⟩,⟨16073, by decide⟩,⟨16074, by decide⟩]
def part4 : List (Fin 77381) := [⟨16075, by decide⟩,⟨16076, by decide⟩,⟨16077, by decide⟩,⟨16078, by decide⟩,⟨16079, by decide⟩,⟨16080, by decide⟩,⟨16081, by decide⟩,⟨16082, by decide⟩,⟨16083, by decide⟩,⟨16084, by decide⟩,⟨16085, by decide⟩,⟨16086, by decide⟩,⟨16087, by decide⟩,⟨16088, by decide⟩,⟨16089, by decide⟩,⟨16090, by decide⟩]
def part5 : List (Fin 77381) := [⟨16091, by decide⟩,⟨16092, by decide⟩,⟨16093, by decide⟩,⟨16094, by decide⟩,⟨16095, by decide⟩,⟨16096, by decide⟩,⟨16097, by decide⟩,⟨16098, by decide⟩,⟨16099, by decide⟩,⟨16100, by decide⟩,⟨16101, by decide⟩,⟨16102, by decide⟩,⟨16103, by decide⟩,⟨16104, by decide⟩,⟨16105, by decide⟩,⟨16106, by decide⟩]
def part6 : List (Fin 77381) := [⟨16107, by decide⟩,⟨16108, by decide⟩,⟨16109, by decide⟩,⟨16110, by decide⟩,⟨16111, by decide⟩,⟨16112, by decide⟩,⟨16113, by decide⟩,⟨16114, by decide⟩,⟨16115, by decide⟩,⟨16116, by decide⟩,⟨16117, by decide⟩,⟨16118, by decide⟩,⟨16119, by decide⟩,⟨16120, by decide⟩,⟨16121, by decide⟩,⟨16122, by decide⟩]
def part7 : List (Fin 77381) := [⟨16123, by decide⟩,⟨16124, by decide⟩,⟨16125, by decide⟩,⟨16126, by decide⟩,⟨16127, by decide⟩,⟨16128, by decide⟩,⟨16129, by decide⟩,⟨16130, by decide⟩,⟨16131, by decide⟩,⟨16132, by decide⟩,⟨16133, by decide⟩,⟨16134, by decide⟩,⟨16135, by decide⟩,⟨16136, by decide⟩,⟨16137, by decide⟩,⟨16138, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16011 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16011 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16011
