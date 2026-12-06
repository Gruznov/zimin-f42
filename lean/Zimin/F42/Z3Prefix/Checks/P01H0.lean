import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P01H0`: IDs 256 … 383

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 1 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P01H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨256, by decide⟩,⟨257, by decide⟩,⟨258, by decide⟩,⟨259, by decide⟩,⟨260, by decide⟩,⟨261, by decide⟩,⟨262, by decide⟩,⟨263, by decide⟩,⟨264, by decide⟩,⟨265, by decide⟩,⟨266, by decide⟩,⟨267, by decide⟩,⟨268, by decide⟩,⟨269, by decide⟩,⟨270, by decide⟩,⟨271, by decide⟩]
def part1 : List (Fin 77381) := [⟨272, by decide⟩,⟨273, by decide⟩,⟨274, by decide⟩,⟨275, by decide⟩,⟨276, by decide⟩,⟨277, by decide⟩,⟨278, by decide⟩,⟨279, by decide⟩,⟨280, by decide⟩,⟨281, by decide⟩,⟨282, by decide⟩,⟨283, by decide⟩,⟨284, by decide⟩,⟨285, by decide⟩,⟨286, by decide⟩,⟨287, by decide⟩]
def part2 : List (Fin 77381) := [⟨288, by decide⟩,⟨289, by decide⟩,⟨290, by decide⟩,⟨291, by decide⟩,⟨292, by decide⟩,⟨293, by decide⟩,⟨294, by decide⟩,⟨295, by decide⟩,⟨296, by decide⟩,⟨297, by decide⟩,⟨298, by decide⟩,⟨299, by decide⟩,⟨300, by decide⟩,⟨301, by decide⟩,⟨302, by decide⟩,⟨303, by decide⟩]
def part3 : List (Fin 77381) := [⟨304, by decide⟩,⟨305, by decide⟩,⟨306, by decide⟩,⟨307, by decide⟩,⟨308, by decide⟩,⟨309, by decide⟩,⟨310, by decide⟩,⟨311, by decide⟩,⟨312, by decide⟩,⟨313, by decide⟩,⟨314, by decide⟩,⟨315, by decide⟩,⟨316, by decide⟩,⟨317, by decide⟩,⟨318, by decide⟩,⟨319, by decide⟩]
def part4 : List (Fin 77381) := [⟨320, by decide⟩,⟨321, by decide⟩,⟨322, by decide⟩,⟨323, by decide⟩,⟨324, by decide⟩,⟨325, by decide⟩,⟨326, by decide⟩,⟨327, by decide⟩,⟨328, by decide⟩,⟨329, by decide⟩,⟨330, by decide⟩,⟨331, by decide⟩,⟨332, by decide⟩,⟨333, by decide⟩,⟨334, by decide⟩,⟨335, by decide⟩]
def part5 : List (Fin 77381) := [⟨336, by decide⟩,⟨337, by decide⟩,⟨338, by decide⟩,⟨339, by decide⟩,⟨340, by decide⟩,⟨341, by decide⟩,⟨342, by decide⟩,⟨343, by decide⟩,⟨344, by decide⟩,⟨345, by decide⟩,⟨346, by decide⟩,⟨347, by decide⟩,⟨348, by decide⟩,⟨349, by decide⟩,⟨350, by decide⟩,⟨351, by decide⟩]
def part6 : List (Fin 77381) := [⟨352, by decide⟩,⟨353, by decide⟩,⟨354, by decide⟩,⟨355, by decide⟩,⟨356, by decide⟩,⟨357, by decide⟩,⟨358, by decide⟩,⟨359, by decide⟩,⟨360, by decide⟩,⟨361, by decide⟩,⟨362, by decide⟩,⟨363, by decide⟩,⟨364, by decide⟩,⟨365, by decide⟩,⟨366, by decide⟩,⟨367, by decide⟩]
def part7 : List (Fin 77381) := [⟨368, by decide⟩,⟨369, by decide⟩,⟨370, by decide⟩,⟨371, by decide⟩,⟨372, by decide⟩,⟨373, by decide⟩,⟨374, by decide⟩,⟨375, by decide⟩,⟨376, by decide⟩,⟨377, by decide⟩,⟨378, by decide⟩,⟨379, by decide⟩,⟨380, by decide⟩,⟨381, by decide⟩,⟨382, by decide⟩,⟨383, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨1, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P01H0
