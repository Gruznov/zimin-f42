import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74183`: IDs 74183 … 74310

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74183 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74183
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74183, by decide⟩,⟨74184, by decide⟩,⟨74185, by decide⟩,⟨74186, by decide⟩,⟨74187, by decide⟩,⟨74188, by decide⟩,⟨74189, by decide⟩,⟨74190, by decide⟩,⟨74191, by decide⟩,⟨74192, by decide⟩,⟨74193, by decide⟩,⟨74194, by decide⟩,⟨74195, by decide⟩,⟨74196, by decide⟩,⟨74197, by decide⟩,⟨74198, by decide⟩]
def part1 : List (Fin 77381) := [⟨74199, by decide⟩,⟨74200, by decide⟩,⟨74201, by decide⟩,⟨74202, by decide⟩,⟨74203, by decide⟩,⟨74204, by decide⟩,⟨74205, by decide⟩,⟨74206, by decide⟩,⟨74207, by decide⟩,⟨74208, by decide⟩,⟨74209, by decide⟩,⟨74210, by decide⟩,⟨74211, by decide⟩,⟨74212, by decide⟩,⟨74213, by decide⟩,⟨74214, by decide⟩]
def part2 : List (Fin 77381) := [⟨74215, by decide⟩,⟨74216, by decide⟩,⟨74217, by decide⟩,⟨74218, by decide⟩,⟨74219, by decide⟩,⟨74220, by decide⟩,⟨74221, by decide⟩,⟨74222, by decide⟩,⟨74223, by decide⟩,⟨74224, by decide⟩,⟨74225, by decide⟩,⟨74226, by decide⟩,⟨74227, by decide⟩,⟨74228, by decide⟩,⟨74229, by decide⟩,⟨74230, by decide⟩]
def part3 : List (Fin 77381) := [⟨74231, by decide⟩,⟨74232, by decide⟩,⟨74233, by decide⟩,⟨74234, by decide⟩,⟨74235, by decide⟩,⟨74236, by decide⟩,⟨74237, by decide⟩,⟨74238, by decide⟩,⟨74239, by decide⟩,⟨74240, by decide⟩,⟨74241, by decide⟩,⟨74242, by decide⟩,⟨74243, by decide⟩,⟨74244, by decide⟩,⟨74245, by decide⟩,⟨74246, by decide⟩]
def part4 : List (Fin 77381) := [⟨74247, by decide⟩,⟨74248, by decide⟩,⟨74249, by decide⟩,⟨74250, by decide⟩,⟨74251, by decide⟩,⟨74252, by decide⟩,⟨74253, by decide⟩,⟨74254, by decide⟩,⟨74255, by decide⟩,⟨74256, by decide⟩,⟨74257, by decide⟩,⟨74258, by decide⟩,⟨74259, by decide⟩,⟨74260, by decide⟩,⟨74261, by decide⟩,⟨74262, by decide⟩]
def part5 : List (Fin 77381) := [⟨74263, by decide⟩,⟨74264, by decide⟩,⟨74265, by decide⟩,⟨74266, by decide⟩,⟨74267, by decide⟩,⟨74268, by decide⟩,⟨74269, by decide⟩,⟨74270, by decide⟩,⟨74271, by decide⟩,⟨74272, by decide⟩,⟨74273, by decide⟩,⟨74274, by decide⟩,⟨74275, by decide⟩,⟨74276, by decide⟩,⟨74277, by decide⟩,⟨74278, by decide⟩]
def part6 : List (Fin 77381) := [⟨74279, by decide⟩,⟨74280, by decide⟩,⟨74281, by decide⟩,⟨74282, by decide⟩,⟨74283, by decide⟩,⟨74284, by decide⟩,⟨74285, by decide⟩,⟨74286, by decide⟩,⟨74287, by decide⟩,⟨74288, by decide⟩,⟨74289, by decide⟩,⟨74290, by decide⟩,⟨74291, by decide⟩,⟨74292, by decide⟩,⟨74293, by decide⟩,⟨74294, by decide⟩]
def part7 : List (Fin 77381) := [⟨74295, by decide⟩,⟨74296, by decide⟩,⟨74297, by decide⟩,⟨74298, by decide⟩,⟨74299, by decide⟩,⟨74300, by decide⟩,⟨74301, by decide⟩,⟨74302, by decide⟩,⟨74303, by decide⟩,⟨74304, by decide⟩,⟨74305, by decide⟩,⟨74306, by decide⟩,⟨74307, by decide⟩,⟨74308, by decide⟩,⟨74309, by decide⟩,⟨74310, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74183 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74183 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74183
