import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56219`: IDs 56219 … 56346

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56219 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56219
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56219, by decide⟩,⟨56220, by decide⟩,⟨56221, by decide⟩,⟨56222, by decide⟩,⟨56223, by decide⟩,⟨56224, by decide⟩,⟨56225, by decide⟩,⟨56226, by decide⟩,⟨56227, by decide⟩,⟨56228, by decide⟩,⟨56229, by decide⟩,⟨56230, by decide⟩,⟨56231, by decide⟩,⟨56232, by decide⟩,⟨56233, by decide⟩,⟨56234, by decide⟩]
def part1 : List (Fin 77381) := [⟨56235, by decide⟩,⟨56236, by decide⟩,⟨56237, by decide⟩,⟨56238, by decide⟩,⟨56239, by decide⟩,⟨56240, by decide⟩,⟨56241, by decide⟩,⟨56242, by decide⟩,⟨56243, by decide⟩,⟨56244, by decide⟩,⟨56245, by decide⟩,⟨56246, by decide⟩,⟨56247, by decide⟩,⟨56248, by decide⟩,⟨56249, by decide⟩,⟨56250, by decide⟩]
def part2 : List (Fin 77381) := [⟨56251, by decide⟩,⟨56252, by decide⟩,⟨56253, by decide⟩,⟨56254, by decide⟩,⟨56255, by decide⟩,⟨56256, by decide⟩,⟨56257, by decide⟩,⟨56258, by decide⟩,⟨56259, by decide⟩,⟨56260, by decide⟩,⟨56261, by decide⟩,⟨56262, by decide⟩,⟨56263, by decide⟩,⟨56264, by decide⟩,⟨56265, by decide⟩,⟨56266, by decide⟩]
def part3 : List (Fin 77381) := [⟨56267, by decide⟩,⟨56268, by decide⟩,⟨56269, by decide⟩,⟨56270, by decide⟩,⟨56271, by decide⟩,⟨56272, by decide⟩,⟨56273, by decide⟩,⟨56274, by decide⟩,⟨56275, by decide⟩,⟨56276, by decide⟩,⟨56277, by decide⟩,⟨56278, by decide⟩,⟨56279, by decide⟩,⟨56280, by decide⟩,⟨56281, by decide⟩,⟨56282, by decide⟩]
def part4 : List (Fin 77381) := [⟨56283, by decide⟩,⟨56284, by decide⟩,⟨56285, by decide⟩,⟨56286, by decide⟩,⟨56287, by decide⟩,⟨56288, by decide⟩,⟨56289, by decide⟩,⟨56290, by decide⟩,⟨56291, by decide⟩,⟨56292, by decide⟩,⟨56293, by decide⟩,⟨56294, by decide⟩,⟨56295, by decide⟩,⟨56296, by decide⟩,⟨56297, by decide⟩,⟨56298, by decide⟩]
def part5 : List (Fin 77381) := [⟨56299, by decide⟩,⟨56300, by decide⟩,⟨56301, by decide⟩,⟨56302, by decide⟩,⟨56303, by decide⟩,⟨56304, by decide⟩,⟨56305, by decide⟩,⟨56306, by decide⟩,⟨56307, by decide⟩,⟨56308, by decide⟩,⟨56309, by decide⟩,⟨56310, by decide⟩,⟨56311, by decide⟩,⟨56312, by decide⟩,⟨56313, by decide⟩,⟨56314, by decide⟩]
def part6 : List (Fin 77381) := [⟨56315, by decide⟩,⟨56316, by decide⟩,⟨56317, by decide⟩,⟨56318, by decide⟩,⟨56319, by decide⟩,⟨56320, by decide⟩,⟨56321, by decide⟩,⟨56322, by decide⟩,⟨56323, by decide⟩,⟨56324, by decide⟩,⟨56325, by decide⟩,⟨56326, by decide⟩,⟨56327, by decide⟩,⟨56328, by decide⟩,⟨56329, by decide⟩,⟨56330, by decide⟩]
def part7 : List (Fin 77381) := [⟨56331, by decide⟩,⟨56332, by decide⟩,⟨56333, by decide⟩,⟨56334, by decide⟩,⟨56335, by decide⟩,⟨56336, by decide⟩,⟨56337, by decide⟩,⟨56338, by decide⟩,⟨56339, by decide⟩,⟨56340, by decide⟩,⟨56341, by decide⟩,⟨56342, by decide⟩,⟨56343, by decide⟩,⟨56344, by decide⟩,⟨56345, by decide⟩,⟨56346, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56219 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56219 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56219
