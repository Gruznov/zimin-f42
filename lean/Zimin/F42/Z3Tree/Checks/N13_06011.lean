import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_06011`: IDs 6011 … 6138

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6011 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_06011
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6011, by decide⟩,⟨6012, by decide⟩,⟨6013, by decide⟩,⟨6014, by decide⟩,⟨6015, by decide⟩,⟨6016, by decide⟩,⟨6017, by decide⟩,⟨6018, by decide⟩,⟨6019, by decide⟩,⟨6020, by decide⟩,⟨6021, by decide⟩,⟨6022, by decide⟩,⟨6023, by decide⟩,⟨6024, by decide⟩,⟨6025, by decide⟩,⟨6026, by decide⟩]
def part1 : List (Fin 77381) := [⟨6027, by decide⟩,⟨6028, by decide⟩,⟨6029, by decide⟩,⟨6030, by decide⟩,⟨6031, by decide⟩,⟨6032, by decide⟩,⟨6033, by decide⟩,⟨6034, by decide⟩,⟨6035, by decide⟩,⟨6036, by decide⟩,⟨6037, by decide⟩,⟨6038, by decide⟩,⟨6039, by decide⟩,⟨6040, by decide⟩,⟨6041, by decide⟩,⟨6042, by decide⟩]
def part2 : List (Fin 77381) := [⟨6043, by decide⟩,⟨6044, by decide⟩,⟨6045, by decide⟩,⟨6046, by decide⟩,⟨6047, by decide⟩,⟨6048, by decide⟩,⟨6049, by decide⟩,⟨6050, by decide⟩,⟨6051, by decide⟩,⟨6052, by decide⟩,⟨6053, by decide⟩,⟨6054, by decide⟩,⟨6055, by decide⟩,⟨6056, by decide⟩,⟨6057, by decide⟩,⟨6058, by decide⟩]
def part3 : List (Fin 77381) := [⟨6059, by decide⟩,⟨6060, by decide⟩,⟨6061, by decide⟩,⟨6062, by decide⟩,⟨6063, by decide⟩,⟨6064, by decide⟩,⟨6065, by decide⟩,⟨6066, by decide⟩,⟨6067, by decide⟩,⟨6068, by decide⟩,⟨6069, by decide⟩,⟨6070, by decide⟩,⟨6071, by decide⟩,⟨6072, by decide⟩,⟨6073, by decide⟩,⟨6074, by decide⟩]
def part4 : List (Fin 77381) := [⟨6075, by decide⟩,⟨6076, by decide⟩,⟨6077, by decide⟩,⟨6078, by decide⟩,⟨6079, by decide⟩,⟨6080, by decide⟩,⟨6081, by decide⟩,⟨6082, by decide⟩,⟨6083, by decide⟩,⟨6084, by decide⟩,⟨6085, by decide⟩,⟨6086, by decide⟩,⟨6087, by decide⟩,⟨6088, by decide⟩,⟨6089, by decide⟩,⟨6090, by decide⟩]
def part5 : List (Fin 77381) := [⟨6091, by decide⟩,⟨6092, by decide⟩,⟨6093, by decide⟩,⟨6094, by decide⟩,⟨6095, by decide⟩,⟨6096, by decide⟩,⟨6097, by decide⟩,⟨6098, by decide⟩,⟨6099, by decide⟩,⟨6100, by decide⟩,⟨6101, by decide⟩,⟨6102, by decide⟩,⟨6103, by decide⟩,⟨6104, by decide⟩,⟨6105, by decide⟩,⟨6106, by decide⟩]
def part6 : List (Fin 77381) := [⟨6107, by decide⟩,⟨6108, by decide⟩,⟨6109, by decide⟩,⟨6110, by decide⟩,⟨6111, by decide⟩,⟨6112, by decide⟩,⟨6113, by decide⟩,⟨6114, by decide⟩,⟨6115, by decide⟩,⟨6116, by decide⟩,⟨6117, by decide⟩,⟨6118, by decide⟩,⟨6119, by decide⟩,⟨6120, by decide⟩,⟨6121, by decide⟩,⟨6122, by decide⟩]
def part7 : List (Fin 77381) := [⟨6123, by decide⟩,⟨6124, by decide⟩,⟨6125, by decide⟩,⟨6126, by decide⟩,⟨6127, by decide⟩,⟨6128, by decide⟩,⟨6129, by decide⟩,⟨6130, by decide⟩,⟨6131, by decide⟩,⟨6132, by decide⟩,⟨6133, by decide⟩,⟨6134, by decide⟩,⟨6135, by decide⟩,⟨6136, by decide⟩,⟨6137, by decide⟩,⟨6138, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6011 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6011 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_06011
