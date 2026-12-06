import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47187`: IDs 47187 … 47314

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47187 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47187
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47187, by decide⟩,⟨47188, by decide⟩,⟨47189, by decide⟩,⟨47190, by decide⟩,⟨47191, by decide⟩,⟨47192, by decide⟩,⟨47193, by decide⟩,⟨47194, by decide⟩,⟨47195, by decide⟩,⟨47196, by decide⟩,⟨47197, by decide⟩,⟨47198, by decide⟩,⟨47199, by decide⟩,⟨47200, by decide⟩,⟨47201, by decide⟩,⟨47202, by decide⟩]
def part1 : List (Fin 77381) := [⟨47203, by decide⟩,⟨47204, by decide⟩,⟨47205, by decide⟩,⟨47206, by decide⟩,⟨47207, by decide⟩,⟨47208, by decide⟩,⟨47209, by decide⟩,⟨47210, by decide⟩,⟨47211, by decide⟩,⟨47212, by decide⟩,⟨47213, by decide⟩,⟨47214, by decide⟩,⟨47215, by decide⟩,⟨47216, by decide⟩,⟨47217, by decide⟩,⟨47218, by decide⟩]
def part2 : List (Fin 77381) := [⟨47219, by decide⟩,⟨47220, by decide⟩,⟨47221, by decide⟩,⟨47222, by decide⟩,⟨47223, by decide⟩,⟨47224, by decide⟩,⟨47225, by decide⟩,⟨47226, by decide⟩,⟨47227, by decide⟩,⟨47228, by decide⟩,⟨47229, by decide⟩,⟨47230, by decide⟩,⟨47231, by decide⟩,⟨47232, by decide⟩,⟨47233, by decide⟩,⟨47234, by decide⟩]
def part3 : List (Fin 77381) := [⟨47235, by decide⟩,⟨47236, by decide⟩,⟨47237, by decide⟩,⟨47238, by decide⟩,⟨47239, by decide⟩,⟨47240, by decide⟩,⟨47241, by decide⟩,⟨47242, by decide⟩,⟨47243, by decide⟩,⟨47244, by decide⟩,⟨47245, by decide⟩,⟨47246, by decide⟩,⟨47247, by decide⟩,⟨47248, by decide⟩,⟨47249, by decide⟩,⟨47250, by decide⟩]
def part4 : List (Fin 77381) := [⟨47251, by decide⟩,⟨47252, by decide⟩,⟨47253, by decide⟩,⟨47254, by decide⟩,⟨47255, by decide⟩,⟨47256, by decide⟩,⟨47257, by decide⟩,⟨47258, by decide⟩,⟨47259, by decide⟩,⟨47260, by decide⟩,⟨47261, by decide⟩,⟨47262, by decide⟩,⟨47263, by decide⟩,⟨47264, by decide⟩,⟨47265, by decide⟩,⟨47266, by decide⟩]
def part5 : List (Fin 77381) := [⟨47267, by decide⟩,⟨47268, by decide⟩,⟨47269, by decide⟩,⟨47270, by decide⟩,⟨47271, by decide⟩,⟨47272, by decide⟩,⟨47273, by decide⟩,⟨47274, by decide⟩,⟨47275, by decide⟩,⟨47276, by decide⟩,⟨47277, by decide⟩,⟨47278, by decide⟩,⟨47279, by decide⟩,⟨47280, by decide⟩,⟨47281, by decide⟩,⟨47282, by decide⟩]
def part6 : List (Fin 77381) := [⟨47283, by decide⟩,⟨47284, by decide⟩,⟨47285, by decide⟩,⟨47286, by decide⟩,⟨47287, by decide⟩,⟨47288, by decide⟩,⟨47289, by decide⟩,⟨47290, by decide⟩,⟨47291, by decide⟩,⟨47292, by decide⟩,⟨47293, by decide⟩,⟨47294, by decide⟩,⟨47295, by decide⟩,⟨47296, by decide⟩,⟨47297, by decide⟩,⟨47298, by decide⟩]
def part7 : List (Fin 77381) := [⟨47299, by decide⟩,⟨47300, by decide⟩,⟨47301, by decide⟩,⟨47302, by decide⟩,⟨47303, by decide⟩,⟨47304, by decide⟩,⟨47305, by decide⟩,⟨47306, by decide⟩,⟨47307, by decide⟩,⟨47308, by decide⟩,⟨47309, by decide⟩,⟨47310, by decide⟩,⟨47311, by decide⟩,⟨47312, by decide⟩,⟨47313, by decide⟩,⟨47314, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47187 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47187 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47187
