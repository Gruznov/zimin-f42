import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52179`: IDs 52179 … 52306

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52179 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52179
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52179, by decide⟩,⟨52180, by decide⟩,⟨52181, by decide⟩,⟨52182, by decide⟩,⟨52183, by decide⟩,⟨52184, by decide⟩,⟨52185, by decide⟩,⟨52186, by decide⟩,⟨52187, by decide⟩,⟨52188, by decide⟩,⟨52189, by decide⟩,⟨52190, by decide⟩,⟨52191, by decide⟩,⟨52192, by decide⟩,⟨52193, by decide⟩,⟨52194, by decide⟩]
def part1 : List (Fin 77381) := [⟨52195, by decide⟩,⟨52196, by decide⟩,⟨52197, by decide⟩,⟨52198, by decide⟩,⟨52199, by decide⟩,⟨52200, by decide⟩,⟨52201, by decide⟩,⟨52202, by decide⟩,⟨52203, by decide⟩,⟨52204, by decide⟩,⟨52205, by decide⟩,⟨52206, by decide⟩,⟨52207, by decide⟩,⟨52208, by decide⟩,⟨52209, by decide⟩,⟨52210, by decide⟩]
def part2 : List (Fin 77381) := [⟨52211, by decide⟩,⟨52212, by decide⟩,⟨52213, by decide⟩,⟨52214, by decide⟩,⟨52215, by decide⟩,⟨52216, by decide⟩,⟨52217, by decide⟩,⟨52218, by decide⟩,⟨52219, by decide⟩,⟨52220, by decide⟩,⟨52221, by decide⟩,⟨52222, by decide⟩,⟨52223, by decide⟩,⟨52224, by decide⟩,⟨52225, by decide⟩,⟨52226, by decide⟩]
def part3 : List (Fin 77381) := [⟨52227, by decide⟩,⟨52228, by decide⟩,⟨52229, by decide⟩,⟨52230, by decide⟩,⟨52231, by decide⟩,⟨52232, by decide⟩,⟨52233, by decide⟩,⟨52234, by decide⟩,⟨52235, by decide⟩,⟨52236, by decide⟩,⟨52237, by decide⟩,⟨52238, by decide⟩,⟨52239, by decide⟩,⟨52240, by decide⟩,⟨52241, by decide⟩,⟨52242, by decide⟩]
def part4 : List (Fin 77381) := [⟨52243, by decide⟩,⟨52244, by decide⟩,⟨52245, by decide⟩,⟨52246, by decide⟩,⟨52247, by decide⟩,⟨52248, by decide⟩,⟨52249, by decide⟩,⟨52250, by decide⟩,⟨52251, by decide⟩,⟨52252, by decide⟩,⟨52253, by decide⟩,⟨52254, by decide⟩,⟨52255, by decide⟩,⟨52256, by decide⟩,⟨52257, by decide⟩,⟨52258, by decide⟩]
def part5 : List (Fin 77381) := [⟨52259, by decide⟩,⟨52260, by decide⟩,⟨52261, by decide⟩,⟨52262, by decide⟩,⟨52263, by decide⟩,⟨52264, by decide⟩,⟨52265, by decide⟩,⟨52266, by decide⟩,⟨52267, by decide⟩,⟨52268, by decide⟩,⟨52269, by decide⟩,⟨52270, by decide⟩,⟨52271, by decide⟩,⟨52272, by decide⟩,⟨52273, by decide⟩,⟨52274, by decide⟩]
def part6 : List (Fin 77381) := [⟨52275, by decide⟩,⟨52276, by decide⟩,⟨52277, by decide⟩,⟨52278, by decide⟩,⟨52279, by decide⟩,⟨52280, by decide⟩,⟨52281, by decide⟩,⟨52282, by decide⟩,⟨52283, by decide⟩,⟨52284, by decide⟩,⟨52285, by decide⟩,⟨52286, by decide⟩,⟨52287, by decide⟩,⟨52288, by decide⟩,⟨52289, by decide⟩,⟨52290, by decide⟩]
def part7 : List (Fin 77381) := [⟨52291, by decide⟩,⟨52292, by decide⟩,⟨52293, by decide⟩,⟨52294, by decide⟩,⟨52295, by decide⟩,⟨52296, by decide⟩,⟨52297, by decide⟩,⟨52298, by decide⟩,⟨52299, by decide⟩,⟨52300, by decide⟩,⟨52301, by decide⟩,⟨52302, by decide⟩,⟨52303, by decide⟩,⟨52304, by decide⟩,⟨52305, by decide⟩,⟨52306, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52179 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52179 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52179
