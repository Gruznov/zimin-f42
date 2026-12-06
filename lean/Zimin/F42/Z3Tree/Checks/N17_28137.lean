import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28137`: IDs 28137 … 28264

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28137 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28137
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28137, by decide⟩,⟨28138, by decide⟩,⟨28139, by decide⟩,⟨28140, by decide⟩,⟨28141, by decide⟩,⟨28142, by decide⟩,⟨28143, by decide⟩,⟨28144, by decide⟩,⟨28145, by decide⟩,⟨28146, by decide⟩,⟨28147, by decide⟩,⟨28148, by decide⟩,⟨28149, by decide⟩,⟨28150, by decide⟩,⟨28151, by decide⟩,⟨28152, by decide⟩]
def part1 : List (Fin 77381) := [⟨28153, by decide⟩,⟨28154, by decide⟩,⟨28155, by decide⟩,⟨28156, by decide⟩,⟨28157, by decide⟩,⟨28158, by decide⟩,⟨28159, by decide⟩,⟨28160, by decide⟩,⟨28161, by decide⟩,⟨28162, by decide⟩,⟨28163, by decide⟩,⟨28164, by decide⟩,⟨28165, by decide⟩,⟨28166, by decide⟩,⟨28167, by decide⟩,⟨28168, by decide⟩]
def part2 : List (Fin 77381) := [⟨28169, by decide⟩,⟨28170, by decide⟩,⟨28171, by decide⟩,⟨28172, by decide⟩,⟨28173, by decide⟩,⟨28174, by decide⟩,⟨28175, by decide⟩,⟨28176, by decide⟩,⟨28177, by decide⟩,⟨28178, by decide⟩,⟨28179, by decide⟩,⟨28180, by decide⟩,⟨28181, by decide⟩,⟨28182, by decide⟩,⟨28183, by decide⟩,⟨28184, by decide⟩]
def part3 : List (Fin 77381) := [⟨28185, by decide⟩,⟨28186, by decide⟩,⟨28187, by decide⟩,⟨28188, by decide⟩,⟨28189, by decide⟩,⟨28190, by decide⟩,⟨28191, by decide⟩,⟨28192, by decide⟩,⟨28193, by decide⟩,⟨28194, by decide⟩,⟨28195, by decide⟩,⟨28196, by decide⟩,⟨28197, by decide⟩,⟨28198, by decide⟩,⟨28199, by decide⟩,⟨28200, by decide⟩]
def part4 : List (Fin 77381) := [⟨28201, by decide⟩,⟨28202, by decide⟩,⟨28203, by decide⟩,⟨28204, by decide⟩,⟨28205, by decide⟩,⟨28206, by decide⟩,⟨28207, by decide⟩,⟨28208, by decide⟩,⟨28209, by decide⟩,⟨28210, by decide⟩,⟨28211, by decide⟩,⟨28212, by decide⟩,⟨28213, by decide⟩,⟨28214, by decide⟩,⟨28215, by decide⟩,⟨28216, by decide⟩]
def part5 : List (Fin 77381) := [⟨28217, by decide⟩,⟨28218, by decide⟩,⟨28219, by decide⟩,⟨28220, by decide⟩,⟨28221, by decide⟩,⟨28222, by decide⟩,⟨28223, by decide⟩,⟨28224, by decide⟩,⟨28225, by decide⟩,⟨28226, by decide⟩,⟨28227, by decide⟩,⟨28228, by decide⟩,⟨28229, by decide⟩,⟨28230, by decide⟩,⟨28231, by decide⟩,⟨28232, by decide⟩]
def part6 : List (Fin 77381) := [⟨28233, by decide⟩,⟨28234, by decide⟩,⟨28235, by decide⟩,⟨28236, by decide⟩,⟨28237, by decide⟩,⟨28238, by decide⟩,⟨28239, by decide⟩,⟨28240, by decide⟩,⟨28241, by decide⟩,⟨28242, by decide⟩,⟨28243, by decide⟩,⟨28244, by decide⟩,⟨28245, by decide⟩,⟨28246, by decide⟩,⟨28247, by decide⟩,⟨28248, by decide⟩]
def part7 : List (Fin 77381) := [⟨28249, by decide⟩,⟨28250, by decide⟩,⟨28251, by decide⟩,⟨28252, by decide⟩,⟨28253, by decide⟩,⟨28254, by decide⟩,⟨28255, by decide⟩,⟨28256, by decide⟩,⟨28257, by decide⟩,⟨28258, by decide⟩,⟨28259, by decide⟩,⟨28260, by decide⟩,⟨28261, by decide⟩,⟨28262, by decide⟩,⟨28263, by decide⟩,⟨28264, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28137 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28137 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28137
