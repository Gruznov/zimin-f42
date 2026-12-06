import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36065`: IDs 36065 … 36192

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36065 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36065
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36065, by decide⟩,⟨36066, by decide⟩,⟨36067, by decide⟩,⟨36068, by decide⟩,⟨36069, by decide⟩,⟨36070, by decide⟩,⟨36071, by decide⟩,⟨36072, by decide⟩,⟨36073, by decide⟩,⟨36074, by decide⟩,⟨36075, by decide⟩,⟨36076, by decide⟩,⟨36077, by decide⟩,⟨36078, by decide⟩,⟨36079, by decide⟩,⟨36080, by decide⟩]
def part1 : List (Fin 77381) := [⟨36081, by decide⟩,⟨36082, by decide⟩,⟨36083, by decide⟩,⟨36084, by decide⟩,⟨36085, by decide⟩,⟨36086, by decide⟩,⟨36087, by decide⟩,⟨36088, by decide⟩,⟨36089, by decide⟩,⟨36090, by decide⟩,⟨36091, by decide⟩,⟨36092, by decide⟩,⟨36093, by decide⟩,⟨36094, by decide⟩,⟨36095, by decide⟩,⟨36096, by decide⟩]
def part2 : List (Fin 77381) := [⟨36097, by decide⟩,⟨36098, by decide⟩,⟨36099, by decide⟩,⟨36100, by decide⟩,⟨36101, by decide⟩,⟨36102, by decide⟩,⟨36103, by decide⟩,⟨36104, by decide⟩,⟨36105, by decide⟩,⟨36106, by decide⟩,⟨36107, by decide⟩,⟨36108, by decide⟩,⟨36109, by decide⟩,⟨36110, by decide⟩,⟨36111, by decide⟩,⟨36112, by decide⟩]
def part3 : List (Fin 77381) := [⟨36113, by decide⟩,⟨36114, by decide⟩,⟨36115, by decide⟩,⟨36116, by decide⟩,⟨36117, by decide⟩,⟨36118, by decide⟩,⟨36119, by decide⟩,⟨36120, by decide⟩,⟨36121, by decide⟩,⟨36122, by decide⟩,⟨36123, by decide⟩,⟨36124, by decide⟩,⟨36125, by decide⟩,⟨36126, by decide⟩,⟨36127, by decide⟩,⟨36128, by decide⟩]
def part4 : List (Fin 77381) := [⟨36129, by decide⟩,⟨36130, by decide⟩,⟨36131, by decide⟩,⟨36132, by decide⟩,⟨36133, by decide⟩,⟨36134, by decide⟩,⟨36135, by decide⟩,⟨36136, by decide⟩,⟨36137, by decide⟩,⟨36138, by decide⟩,⟨36139, by decide⟩,⟨36140, by decide⟩,⟨36141, by decide⟩,⟨36142, by decide⟩,⟨36143, by decide⟩,⟨36144, by decide⟩]
def part5 : List (Fin 77381) := [⟨36145, by decide⟩,⟨36146, by decide⟩,⟨36147, by decide⟩,⟨36148, by decide⟩,⟨36149, by decide⟩,⟨36150, by decide⟩,⟨36151, by decide⟩,⟨36152, by decide⟩,⟨36153, by decide⟩,⟨36154, by decide⟩,⟨36155, by decide⟩,⟨36156, by decide⟩,⟨36157, by decide⟩,⟨36158, by decide⟩,⟨36159, by decide⟩,⟨36160, by decide⟩]
def part6 : List (Fin 77381) := [⟨36161, by decide⟩,⟨36162, by decide⟩,⟨36163, by decide⟩,⟨36164, by decide⟩,⟨36165, by decide⟩,⟨36166, by decide⟩,⟨36167, by decide⟩,⟨36168, by decide⟩,⟨36169, by decide⟩,⟨36170, by decide⟩,⟨36171, by decide⟩,⟨36172, by decide⟩,⟨36173, by decide⟩,⟨36174, by decide⟩,⟨36175, by decide⟩,⟨36176, by decide⟩]
def part7 : List (Fin 77381) := [⟨36177, by decide⟩,⟨36178, by decide⟩,⟨36179, by decide⟩,⟨36180, by decide⟩,⟨36181, by decide⟩,⟨36182, by decide⟩,⟨36183, by decide⟩,⟨36184, by decide⟩,⟨36185, by decide⟩,⟨36186, by decide⟩,⟨36187, by decide⟩,⟨36188, by decide⟩,⟨36189, by decide⟩,⟨36190, by decide⟩,⟨36191, by decide⟩,⟨36192, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36065 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36065 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36065
