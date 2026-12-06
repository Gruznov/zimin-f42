import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31201`: IDs 31201 … 31328

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31201 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31201
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31201, by decide⟩,⟨31202, by decide⟩,⟨31203, by decide⟩,⟨31204, by decide⟩,⟨31205, by decide⟩,⟨31206, by decide⟩,⟨31207, by decide⟩,⟨31208, by decide⟩,⟨31209, by decide⟩,⟨31210, by decide⟩,⟨31211, by decide⟩,⟨31212, by decide⟩,⟨31213, by decide⟩,⟨31214, by decide⟩,⟨31215, by decide⟩,⟨31216, by decide⟩]
def part1 : List (Fin 77381) := [⟨31217, by decide⟩,⟨31218, by decide⟩,⟨31219, by decide⟩,⟨31220, by decide⟩,⟨31221, by decide⟩,⟨31222, by decide⟩,⟨31223, by decide⟩,⟨31224, by decide⟩,⟨31225, by decide⟩,⟨31226, by decide⟩,⟨31227, by decide⟩,⟨31228, by decide⟩,⟨31229, by decide⟩,⟨31230, by decide⟩,⟨31231, by decide⟩,⟨31232, by decide⟩]
def part2 : List (Fin 77381) := [⟨31233, by decide⟩,⟨31234, by decide⟩,⟨31235, by decide⟩,⟨31236, by decide⟩,⟨31237, by decide⟩,⟨31238, by decide⟩,⟨31239, by decide⟩,⟨31240, by decide⟩,⟨31241, by decide⟩,⟨31242, by decide⟩,⟨31243, by decide⟩,⟨31244, by decide⟩,⟨31245, by decide⟩,⟨31246, by decide⟩,⟨31247, by decide⟩,⟨31248, by decide⟩]
def part3 : List (Fin 77381) := [⟨31249, by decide⟩,⟨31250, by decide⟩,⟨31251, by decide⟩,⟨31252, by decide⟩,⟨31253, by decide⟩,⟨31254, by decide⟩,⟨31255, by decide⟩,⟨31256, by decide⟩,⟨31257, by decide⟩,⟨31258, by decide⟩,⟨31259, by decide⟩,⟨31260, by decide⟩,⟨31261, by decide⟩,⟨31262, by decide⟩,⟨31263, by decide⟩,⟨31264, by decide⟩]
def part4 : List (Fin 77381) := [⟨31265, by decide⟩,⟨31266, by decide⟩,⟨31267, by decide⟩,⟨31268, by decide⟩,⟨31269, by decide⟩,⟨31270, by decide⟩,⟨31271, by decide⟩,⟨31272, by decide⟩,⟨31273, by decide⟩,⟨31274, by decide⟩,⟨31275, by decide⟩,⟨31276, by decide⟩,⟨31277, by decide⟩,⟨31278, by decide⟩,⟨31279, by decide⟩,⟨31280, by decide⟩]
def part5 : List (Fin 77381) := [⟨31281, by decide⟩,⟨31282, by decide⟩,⟨31283, by decide⟩,⟨31284, by decide⟩,⟨31285, by decide⟩,⟨31286, by decide⟩,⟨31287, by decide⟩,⟨31288, by decide⟩,⟨31289, by decide⟩,⟨31290, by decide⟩,⟨31291, by decide⟩,⟨31292, by decide⟩,⟨31293, by decide⟩,⟨31294, by decide⟩,⟨31295, by decide⟩,⟨31296, by decide⟩]
def part6 : List (Fin 77381) := [⟨31297, by decide⟩,⟨31298, by decide⟩,⟨31299, by decide⟩,⟨31300, by decide⟩,⟨31301, by decide⟩,⟨31302, by decide⟩,⟨31303, by decide⟩,⟨31304, by decide⟩,⟨31305, by decide⟩,⟨31306, by decide⟩,⟨31307, by decide⟩,⟨31308, by decide⟩,⟨31309, by decide⟩,⟨31310, by decide⟩,⟨31311, by decide⟩,⟨31312, by decide⟩]
def part7 : List (Fin 77381) := [⟨31313, by decide⟩,⟨31314, by decide⟩,⟨31315, by decide⟩,⟨31316, by decide⟩,⟨31317, by decide⟩,⟨31318, by decide⟩,⟨31319, by decide⟩,⟨31320, by decide⟩,⟨31321, by decide⟩,⟨31322, by decide⟩,⟨31323, by decide⟩,⟨31324, by decide⟩,⟨31325, by decide⟩,⟨31326, by decide⟩,⟨31327, by decide⟩,⟨31328, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31201 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31201 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31201
