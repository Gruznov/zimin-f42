import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56091`: IDs 56091 … 56218

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56091 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56091
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56091, by decide⟩,⟨56092, by decide⟩,⟨56093, by decide⟩,⟨56094, by decide⟩,⟨56095, by decide⟩,⟨56096, by decide⟩,⟨56097, by decide⟩,⟨56098, by decide⟩,⟨56099, by decide⟩,⟨56100, by decide⟩,⟨56101, by decide⟩,⟨56102, by decide⟩,⟨56103, by decide⟩,⟨56104, by decide⟩,⟨56105, by decide⟩,⟨56106, by decide⟩]
def part1 : List (Fin 77381) := [⟨56107, by decide⟩,⟨56108, by decide⟩,⟨56109, by decide⟩,⟨56110, by decide⟩,⟨56111, by decide⟩,⟨56112, by decide⟩,⟨56113, by decide⟩,⟨56114, by decide⟩,⟨56115, by decide⟩,⟨56116, by decide⟩,⟨56117, by decide⟩,⟨56118, by decide⟩,⟨56119, by decide⟩,⟨56120, by decide⟩,⟨56121, by decide⟩,⟨56122, by decide⟩]
def part2 : List (Fin 77381) := [⟨56123, by decide⟩,⟨56124, by decide⟩,⟨56125, by decide⟩,⟨56126, by decide⟩,⟨56127, by decide⟩,⟨56128, by decide⟩,⟨56129, by decide⟩,⟨56130, by decide⟩,⟨56131, by decide⟩,⟨56132, by decide⟩,⟨56133, by decide⟩,⟨56134, by decide⟩,⟨56135, by decide⟩,⟨56136, by decide⟩,⟨56137, by decide⟩,⟨56138, by decide⟩]
def part3 : List (Fin 77381) := [⟨56139, by decide⟩,⟨56140, by decide⟩,⟨56141, by decide⟩,⟨56142, by decide⟩,⟨56143, by decide⟩,⟨56144, by decide⟩,⟨56145, by decide⟩,⟨56146, by decide⟩,⟨56147, by decide⟩,⟨56148, by decide⟩,⟨56149, by decide⟩,⟨56150, by decide⟩,⟨56151, by decide⟩,⟨56152, by decide⟩,⟨56153, by decide⟩,⟨56154, by decide⟩]
def part4 : List (Fin 77381) := [⟨56155, by decide⟩,⟨56156, by decide⟩,⟨56157, by decide⟩,⟨56158, by decide⟩,⟨56159, by decide⟩,⟨56160, by decide⟩,⟨56161, by decide⟩,⟨56162, by decide⟩,⟨56163, by decide⟩,⟨56164, by decide⟩,⟨56165, by decide⟩,⟨56166, by decide⟩,⟨56167, by decide⟩,⟨56168, by decide⟩,⟨56169, by decide⟩,⟨56170, by decide⟩]
def part5 : List (Fin 77381) := [⟨56171, by decide⟩,⟨56172, by decide⟩,⟨56173, by decide⟩,⟨56174, by decide⟩,⟨56175, by decide⟩,⟨56176, by decide⟩,⟨56177, by decide⟩,⟨56178, by decide⟩,⟨56179, by decide⟩,⟨56180, by decide⟩,⟨56181, by decide⟩,⟨56182, by decide⟩,⟨56183, by decide⟩,⟨56184, by decide⟩,⟨56185, by decide⟩,⟨56186, by decide⟩]
def part6 : List (Fin 77381) := [⟨56187, by decide⟩,⟨56188, by decide⟩,⟨56189, by decide⟩,⟨56190, by decide⟩,⟨56191, by decide⟩,⟨56192, by decide⟩,⟨56193, by decide⟩,⟨56194, by decide⟩,⟨56195, by decide⟩,⟨56196, by decide⟩,⟨56197, by decide⟩,⟨56198, by decide⟩,⟨56199, by decide⟩,⟨56200, by decide⟩,⟨56201, by decide⟩,⟨56202, by decide⟩]
def part7 : List (Fin 77381) := [⟨56203, by decide⟩,⟨56204, by decide⟩,⟨56205, by decide⟩,⟨56206, by decide⟩,⟨56207, by decide⟩,⟨56208, by decide⟩,⟨56209, by decide⟩,⟨56210, by decide⟩,⟨56211, by decide⟩,⟨56212, by decide⟩,⟨56213, by decide⟩,⟨56214, by decide⟩,⟨56215, by decide⟩,⟨56216, by decide⟩,⟨56217, by decide⟩,⟨56218, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56091 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56091 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56091
