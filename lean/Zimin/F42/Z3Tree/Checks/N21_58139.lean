import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58139`: IDs 58139 … 58266

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58139 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58139
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58139, by decide⟩,⟨58140, by decide⟩,⟨58141, by decide⟩,⟨58142, by decide⟩,⟨58143, by decide⟩,⟨58144, by decide⟩,⟨58145, by decide⟩,⟨58146, by decide⟩,⟨58147, by decide⟩,⟨58148, by decide⟩,⟨58149, by decide⟩,⟨58150, by decide⟩,⟨58151, by decide⟩,⟨58152, by decide⟩,⟨58153, by decide⟩,⟨58154, by decide⟩]
def part1 : List (Fin 77381) := [⟨58155, by decide⟩,⟨58156, by decide⟩,⟨58157, by decide⟩,⟨58158, by decide⟩,⟨58159, by decide⟩,⟨58160, by decide⟩,⟨58161, by decide⟩,⟨58162, by decide⟩,⟨58163, by decide⟩,⟨58164, by decide⟩,⟨58165, by decide⟩,⟨58166, by decide⟩,⟨58167, by decide⟩,⟨58168, by decide⟩,⟨58169, by decide⟩,⟨58170, by decide⟩]
def part2 : List (Fin 77381) := [⟨58171, by decide⟩,⟨58172, by decide⟩,⟨58173, by decide⟩,⟨58174, by decide⟩,⟨58175, by decide⟩,⟨58176, by decide⟩,⟨58177, by decide⟩,⟨58178, by decide⟩,⟨58179, by decide⟩,⟨58180, by decide⟩,⟨58181, by decide⟩,⟨58182, by decide⟩,⟨58183, by decide⟩,⟨58184, by decide⟩,⟨58185, by decide⟩,⟨58186, by decide⟩]
def part3 : List (Fin 77381) := [⟨58187, by decide⟩,⟨58188, by decide⟩,⟨58189, by decide⟩,⟨58190, by decide⟩,⟨58191, by decide⟩,⟨58192, by decide⟩,⟨58193, by decide⟩,⟨58194, by decide⟩,⟨58195, by decide⟩,⟨58196, by decide⟩,⟨58197, by decide⟩,⟨58198, by decide⟩,⟨58199, by decide⟩,⟨58200, by decide⟩,⟨58201, by decide⟩,⟨58202, by decide⟩]
def part4 : List (Fin 77381) := [⟨58203, by decide⟩,⟨58204, by decide⟩,⟨58205, by decide⟩,⟨58206, by decide⟩,⟨58207, by decide⟩,⟨58208, by decide⟩,⟨58209, by decide⟩,⟨58210, by decide⟩,⟨58211, by decide⟩,⟨58212, by decide⟩,⟨58213, by decide⟩,⟨58214, by decide⟩,⟨58215, by decide⟩,⟨58216, by decide⟩,⟨58217, by decide⟩,⟨58218, by decide⟩]
def part5 : List (Fin 77381) := [⟨58219, by decide⟩,⟨58220, by decide⟩,⟨58221, by decide⟩,⟨58222, by decide⟩,⟨58223, by decide⟩,⟨58224, by decide⟩,⟨58225, by decide⟩,⟨58226, by decide⟩,⟨58227, by decide⟩,⟨58228, by decide⟩,⟨58229, by decide⟩,⟨58230, by decide⟩,⟨58231, by decide⟩,⟨58232, by decide⟩,⟨58233, by decide⟩,⟨58234, by decide⟩]
def part6 : List (Fin 77381) := [⟨58235, by decide⟩,⟨58236, by decide⟩,⟨58237, by decide⟩,⟨58238, by decide⟩,⟨58239, by decide⟩,⟨58240, by decide⟩,⟨58241, by decide⟩,⟨58242, by decide⟩,⟨58243, by decide⟩,⟨58244, by decide⟩,⟨58245, by decide⟩,⟨58246, by decide⟩,⟨58247, by decide⟩,⟨58248, by decide⟩,⟨58249, by decide⟩,⟨58250, by decide⟩]
def part7 : List (Fin 77381) := [⟨58251, by decide⟩,⟨58252, by decide⟩,⟨58253, by decide⟩,⟨58254, by decide⟩,⟨58255, by decide⟩,⟨58256, by decide⟩,⟨58257, by decide⟩,⟨58258, by decide⟩,⟨58259, by decide⟩,⟨58260, by decide⟩,⟨58261, by decide⟩,⟨58262, by decide⟩,⟨58263, by decide⟩,⟨58264, by decide⟩,⟨58265, by decide⟩,⟨58266, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58139 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58139 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58139
