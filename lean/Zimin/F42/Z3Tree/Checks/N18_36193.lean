import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36193`: IDs 36193 … 36320

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36193 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36193
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36193, by decide⟩,⟨36194, by decide⟩,⟨36195, by decide⟩,⟨36196, by decide⟩,⟨36197, by decide⟩,⟨36198, by decide⟩,⟨36199, by decide⟩,⟨36200, by decide⟩,⟨36201, by decide⟩,⟨36202, by decide⟩,⟨36203, by decide⟩,⟨36204, by decide⟩,⟨36205, by decide⟩,⟨36206, by decide⟩,⟨36207, by decide⟩,⟨36208, by decide⟩]
def part1 : List (Fin 77381) := [⟨36209, by decide⟩,⟨36210, by decide⟩,⟨36211, by decide⟩,⟨36212, by decide⟩,⟨36213, by decide⟩,⟨36214, by decide⟩,⟨36215, by decide⟩,⟨36216, by decide⟩,⟨36217, by decide⟩,⟨36218, by decide⟩,⟨36219, by decide⟩,⟨36220, by decide⟩,⟨36221, by decide⟩,⟨36222, by decide⟩,⟨36223, by decide⟩,⟨36224, by decide⟩]
def part2 : List (Fin 77381) := [⟨36225, by decide⟩,⟨36226, by decide⟩,⟨36227, by decide⟩,⟨36228, by decide⟩,⟨36229, by decide⟩,⟨36230, by decide⟩,⟨36231, by decide⟩,⟨36232, by decide⟩,⟨36233, by decide⟩,⟨36234, by decide⟩,⟨36235, by decide⟩,⟨36236, by decide⟩,⟨36237, by decide⟩,⟨36238, by decide⟩,⟨36239, by decide⟩,⟨36240, by decide⟩]
def part3 : List (Fin 77381) := [⟨36241, by decide⟩,⟨36242, by decide⟩,⟨36243, by decide⟩,⟨36244, by decide⟩,⟨36245, by decide⟩,⟨36246, by decide⟩,⟨36247, by decide⟩,⟨36248, by decide⟩,⟨36249, by decide⟩,⟨36250, by decide⟩,⟨36251, by decide⟩,⟨36252, by decide⟩,⟨36253, by decide⟩,⟨36254, by decide⟩,⟨36255, by decide⟩,⟨36256, by decide⟩]
def part4 : List (Fin 77381) := [⟨36257, by decide⟩,⟨36258, by decide⟩,⟨36259, by decide⟩,⟨36260, by decide⟩,⟨36261, by decide⟩,⟨36262, by decide⟩,⟨36263, by decide⟩,⟨36264, by decide⟩,⟨36265, by decide⟩,⟨36266, by decide⟩,⟨36267, by decide⟩,⟨36268, by decide⟩,⟨36269, by decide⟩,⟨36270, by decide⟩,⟨36271, by decide⟩,⟨36272, by decide⟩]
def part5 : List (Fin 77381) := [⟨36273, by decide⟩,⟨36274, by decide⟩,⟨36275, by decide⟩,⟨36276, by decide⟩,⟨36277, by decide⟩,⟨36278, by decide⟩,⟨36279, by decide⟩,⟨36280, by decide⟩,⟨36281, by decide⟩,⟨36282, by decide⟩,⟨36283, by decide⟩,⟨36284, by decide⟩,⟨36285, by decide⟩,⟨36286, by decide⟩,⟨36287, by decide⟩,⟨36288, by decide⟩]
def part6 : List (Fin 77381) := [⟨36289, by decide⟩,⟨36290, by decide⟩,⟨36291, by decide⟩,⟨36292, by decide⟩,⟨36293, by decide⟩,⟨36294, by decide⟩,⟨36295, by decide⟩,⟨36296, by decide⟩,⟨36297, by decide⟩,⟨36298, by decide⟩,⟨36299, by decide⟩,⟨36300, by decide⟩,⟨36301, by decide⟩,⟨36302, by decide⟩,⟨36303, by decide⟩,⟨36304, by decide⟩]
def part7 : List (Fin 77381) := [⟨36305, by decide⟩,⟨36306, by decide⟩,⟨36307, by decide⟩,⟨36308, by decide⟩,⟨36309, by decide⟩,⟨36310, by decide⟩,⟨36311, by decide⟩,⟨36312, by decide⟩,⟨36313, by decide⟩,⟨36314, by decide⟩,⟨36315, by decide⟩,⟨36316, by decide⟩,⟨36317, by decide⟩,⟨36318, by decide⟩,⟨36319, by decide⟩,⟨36320, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36193 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36193 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36193
