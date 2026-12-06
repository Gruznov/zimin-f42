import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_15243`: IDs 15243 … 15370

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 15243 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_15243
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨15243, by decide⟩,⟨15244, by decide⟩,⟨15245, by decide⟩,⟨15246, by decide⟩,⟨15247, by decide⟩,⟨15248, by decide⟩,⟨15249, by decide⟩,⟨15250, by decide⟩,⟨15251, by decide⟩,⟨15252, by decide⟩,⟨15253, by decide⟩,⟨15254, by decide⟩,⟨15255, by decide⟩,⟨15256, by decide⟩,⟨15257, by decide⟩,⟨15258, by decide⟩]
def part1 : List (Fin 77381) := [⟨15259, by decide⟩,⟨15260, by decide⟩,⟨15261, by decide⟩,⟨15262, by decide⟩,⟨15263, by decide⟩,⟨15264, by decide⟩,⟨15265, by decide⟩,⟨15266, by decide⟩,⟨15267, by decide⟩,⟨15268, by decide⟩,⟨15269, by decide⟩,⟨15270, by decide⟩,⟨15271, by decide⟩,⟨15272, by decide⟩,⟨15273, by decide⟩,⟨15274, by decide⟩]
def part2 : List (Fin 77381) := [⟨15275, by decide⟩,⟨15276, by decide⟩,⟨15277, by decide⟩,⟨15278, by decide⟩,⟨15279, by decide⟩,⟨15280, by decide⟩,⟨15281, by decide⟩,⟨15282, by decide⟩,⟨15283, by decide⟩,⟨15284, by decide⟩,⟨15285, by decide⟩,⟨15286, by decide⟩,⟨15287, by decide⟩,⟨15288, by decide⟩,⟨15289, by decide⟩,⟨15290, by decide⟩]
def part3 : List (Fin 77381) := [⟨15291, by decide⟩,⟨15292, by decide⟩,⟨15293, by decide⟩,⟨15294, by decide⟩,⟨15295, by decide⟩,⟨15296, by decide⟩,⟨15297, by decide⟩,⟨15298, by decide⟩,⟨15299, by decide⟩,⟨15300, by decide⟩,⟨15301, by decide⟩,⟨15302, by decide⟩,⟨15303, by decide⟩,⟨15304, by decide⟩,⟨15305, by decide⟩,⟨15306, by decide⟩]
def part4 : List (Fin 77381) := [⟨15307, by decide⟩,⟨15308, by decide⟩,⟨15309, by decide⟩,⟨15310, by decide⟩,⟨15311, by decide⟩,⟨15312, by decide⟩,⟨15313, by decide⟩,⟨15314, by decide⟩,⟨15315, by decide⟩,⟨15316, by decide⟩,⟨15317, by decide⟩,⟨15318, by decide⟩,⟨15319, by decide⟩,⟨15320, by decide⟩,⟨15321, by decide⟩,⟨15322, by decide⟩]
def part5 : List (Fin 77381) := [⟨15323, by decide⟩,⟨15324, by decide⟩,⟨15325, by decide⟩,⟨15326, by decide⟩,⟨15327, by decide⟩,⟨15328, by decide⟩,⟨15329, by decide⟩,⟨15330, by decide⟩,⟨15331, by decide⟩,⟨15332, by decide⟩,⟨15333, by decide⟩,⟨15334, by decide⟩,⟨15335, by decide⟩,⟨15336, by decide⟩,⟨15337, by decide⟩,⟨15338, by decide⟩]
def part6 : List (Fin 77381) := [⟨15339, by decide⟩,⟨15340, by decide⟩,⟨15341, by decide⟩,⟨15342, by decide⟩,⟨15343, by decide⟩,⟨15344, by decide⟩,⟨15345, by decide⟩,⟨15346, by decide⟩,⟨15347, by decide⟩,⟨15348, by decide⟩,⟨15349, by decide⟩,⟨15350, by decide⟩,⟨15351, by decide⟩,⟨15352, by decide⟩,⟨15353, by decide⟩,⟨15354, by decide⟩]
def part7 : List (Fin 77381) := [⟨15355, by decide⟩,⟨15356, by decide⟩,⟨15357, by decide⟩,⟨15358, by decide⟩,⟨15359, by decide⟩,⟨15360, by decide⟩,⟨15361, by decide⟩,⟨15362, by decide⟩,⟨15363, by decide⟩,⟨15364, by decide⟩,⟨15365, by decide⟩,⟨15366, by decide⟩,⟨15367, by decide⟩,⟨15368, by decide⟩,⟨15369, by decide⟩,⟨15370, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15243 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15243 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_15243
