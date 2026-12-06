import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49235`: IDs 49235 … 49362

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49235 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49235
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49235, by decide⟩,⟨49236, by decide⟩,⟨49237, by decide⟩,⟨49238, by decide⟩,⟨49239, by decide⟩,⟨49240, by decide⟩,⟨49241, by decide⟩,⟨49242, by decide⟩,⟨49243, by decide⟩,⟨49244, by decide⟩,⟨49245, by decide⟩,⟨49246, by decide⟩,⟨49247, by decide⟩,⟨49248, by decide⟩,⟨49249, by decide⟩,⟨49250, by decide⟩]
def part1 : List (Fin 77381) := [⟨49251, by decide⟩,⟨49252, by decide⟩,⟨49253, by decide⟩,⟨49254, by decide⟩,⟨49255, by decide⟩,⟨49256, by decide⟩,⟨49257, by decide⟩,⟨49258, by decide⟩,⟨49259, by decide⟩,⟨49260, by decide⟩,⟨49261, by decide⟩,⟨49262, by decide⟩,⟨49263, by decide⟩,⟨49264, by decide⟩,⟨49265, by decide⟩,⟨49266, by decide⟩]
def part2 : List (Fin 77381) := [⟨49267, by decide⟩,⟨49268, by decide⟩,⟨49269, by decide⟩,⟨49270, by decide⟩,⟨49271, by decide⟩,⟨49272, by decide⟩,⟨49273, by decide⟩,⟨49274, by decide⟩,⟨49275, by decide⟩,⟨49276, by decide⟩,⟨49277, by decide⟩,⟨49278, by decide⟩,⟨49279, by decide⟩,⟨49280, by decide⟩,⟨49281, by decide⟩,⟨49282, by decide⟩]
def part3 : List (Fin 77381) := [⟨49283, by decide⟩,⟨49284, by decide⟩,⟨49285, by decide⟩,⟨49286, by decide⟩,⟨49287, by decide⟩,⟨49288, by decide⟩,⟨49289, by decide⟩,⟨49290, by decide⟩,⟨49291, by decide⟩,⟨49292, by decide⟩,⟨49293, by decide⟩,⟨49294, by decide⟩,⟨49295, by decide⟩,⟨49296, by decide⟩,⟨49297, by decide⟩,⟨49298, by decide⟩]
def part4 : List (Fin 77381) := [⟨49299, by decide⟩,⟨49300, by decide⟩,⟨49301, by decide⟩,⟨49302, by decide⟩,⟨49303, by decide⟩,⟨49304, by decide⟩,⟨49305, by decide⟩,⟨49306, by decide⟩,⟨49307, by decide⟩,⟨49308, by decide⟩,⟨49309, by decide⟩,⟨49310, by decide⟩,⟨49311, by decide⟩,⟨49312, by decide⟩,⟨49313, by decide⟩,⟨49314, by decide⟩]
def part5 : List (Fin 77381) := [⟨49315, by decide⟩,⟨49316, by decide⟩,⟨49317, by decide⟩,⟨49318, by decide⟩,⟨49319, by decide⟩,⟨49320, by decide⟩,⟨49321, by decide⟩,⟨49322, by decide⟩,⟨49323, by decide⟩,⟨49324, by decide⟩,⟨49325, by decide⟩,⟨49326, by decide⟩,⟨49327, by decide⟩,⟨49328, by decide⟩,⟨49329, by decide⟩,⟨49330, by decide⟩]
def part6 : List (Fin 77381) := [⟨49331, by decide⟩,⟨49332, by decide⟩,⟨49333, by decide⟩,⟨49334, by decide⟩,⟨49335, by decide⟩,⟨49336, by decide⟩,⟨49337, by decide⟩,⟨49338, by decide⟩,⟨49339, by decide⟩,⟨49340, by decide⟩,⟨49341, by decide⟩,⟨49342, by decide⟩,⟨49343, by decide⟩,⟨49344, by decide⟩,⟨49345, by decide⟩,⟨49346, by decide⟩]
def part7 : List (Fin 77381) := [⟨49347, by decide⟩,⟨49348, by decide⟩,⟨49349, by decide⟩,⟨49350, by decide⟩,⟨49351, by decide⟩,⟨49352, by decide⟩,⟨49353, by decide⟩,⟨49354, by decide⟩,⟨49355, by decide⟩,⟨49356, by decide⟩,⟨49357, by decide⟩,⟨49358, by decide⟩,⟨49359, by decide⟩,⟨49360, by decide⟩,⟨49361, by decide⟩,⟨49362, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49235 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49235 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49235
