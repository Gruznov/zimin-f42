import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55195`: IDs 55195 … 55322

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55195 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55195
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55195, by decide⟩,⟨55196, by decide⟩,⟨55197, by decide⟩,⟨55198, by decide⟩,⟨55199, by decide⟩,⟨55200, by decide⟩,⟨55201, by decide⟩,⟨55202, by decide⟩,⟨55203, by decide⟩,⟨55204, by decide⟩,⟨55205, by decide⟩,⟨55206, by decide⟩,⟨55207, by decide⟩,⟨55208, by decide⟩,⟨55209, by decide⟩,⟨55210, by decide⟩]
def part1 : List (Fin 77381) := [⟨55211, by decide⟩,⟨55212, by decide⟩,⟨55213, by decide⟩,⟨55214, by decide⟩,⟨55215, by decide⟩,⟨55216, by decide⟩,⟨55217, by decide⟩,⟨55218, by decide⟩,⟨55219, by decide⟩,⟨55220, by decide⟩,⟨55221, by decide⟩,⟨55222, by decide⟩,⟨55223, by decide⟩,⟨55224, by decide⟩,⟨55225, by decide⟩,⟨55226, by decide⟩]
def part2 : List (Fin 77381) := [⟨55227, by decide⟩,⟨55228, by decide⟩,⟨55229, by decide⟩,⟨55230, by decide⟩,⟨55231, by decide⟩,⟨55232, by decide⟩,⟨55233, by decide⟩,⟨55234, by decide⟩,⟨55235, by decide⟩,⟨55236, by decide⟩,⟨55237, by decide⟩,⟨55238, by decide⟩,⟨55239, by decide⟩,⟨55240, by decide⟩,⟨55241, by decide⟩,⟨55242, by decide⟩]
def part3 : List (Fin 77381) := [⟨55243, by decide⟩,⟨55244, by decide⟩,⟨55245, by decide⟩,⟨55246, by decide⟩,⟨55247, by decide⟩,⟨55248, by decide⟩,⟨55249, by decide⟩,⟨55250, by decide⟩,⟨55251, by decide⟩,⟨55252, by decide⟩,⟨55253, by decide⟩,⟨55254, by decide⟩,⟨55255, by decide⟩,⟨55256, by decide⟩,⟨55257, by decide⟩,⟨55258, by decide⟩]
def part4 : List (Fin 77381) := [⟨55259, by decide⟩,⟨55260, by decide⟩,⟨55261, by decide⟩,⟨55262, by decide⟩,⟨55263, by decide⟩,⟨55264, by decide⟩,⟨55265, by decide⟩,⟨55266, by decide⟩,⟨55267, by decide⟩,⟨55268, by decide⟩,⟨55269, by decide⟩,⟨55270, by decide⟩,⟨55271, by decide⟩,⟨55272, by decide⟩,⟨55273, by decide⟩,⟨55274, by decide⟩]
def part5 : List (Fin 77381) := [⟨55275, by decide⟩,⟨55276, by decide⟩,⟨55277, by decide⟩,⟨55278, by decide⟩,⟨55279, by decide⟩,⟨55280, by decide⟩,⟨55281, by decide⟩,⟨55282, by decide⟩,⟨55283, by decide⟩,⟨55284, by decide⟩,⟨55285, by decide⟩,⟨55286, by decide⟩,⟨55287, by decide⟩,⟨55288, by decide⟩,⟨55289, by decide⟩,⟨55290, by decide⟩]
def part6 : List (Fin 77381) := [⟨55291, by decide⟩,⟨55292, by decide⟩,⟨55293, by decide⟩,⟨55294, by decide⟩,⟨55295, by decide⟩,⟨55296, by decide⟩,⟨55297, by decide⟩,⟨55298, by decide⟩,⟨55299, by decide⟩,⟨55300, by decide⟩,⟨55301, by decide⟩,⟨55302, by decide⟩,⟨55303, by decide⟩,⟨55304, by decide⟩,⟨55305, by decide⟩,⟨55306, by decide⟩]
def part7 : List (Fin 77381) := [⟨55307, by decide⟩,⟨55308, by decide⟩,⟨55309, by decide⟩,⟨55310, by decide⟩,⟨55311, by decide⟩,⟨55312, by decide⟩,⟨55313, by decide⟩,⟨55314, by decide⟩,⟨55315, by decide⟩,⟨55316, by decide⟩,⟨55317, by decide⟩,⟨55318, by decide⟩,⟨55319, by decide⟩,⟨55320, by decide⟩,⟨55321, by decide⟩,⟨55322, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55195 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55195 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55195
