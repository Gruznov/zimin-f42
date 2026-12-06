import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44195`: IDs 44195 … 44322

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44195 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44195
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44195, by decide⟩,⟨44196, by decide⟩,⟨44197, by decide⟩,⟨44198, by decide⟩,⟨44199, by decide⟩,⟨44200, by decide⟩,⟨44201, by decide⟩,⟨44202, by decide⟩,⟨44203, by decide⟩,⟨44204, by decide⟩,⟨44205, by decide⟩,⟨44206, by decide⟩,⟨44207, by decide⟩,⟨44208, by decide⟩,⟨44209, by decide⟩,⟨44210, by decide⟩]
def part1 : List (Fin 77381) := [⟨44211, by decide⟩,⟨44212, by decide⟩,⟨44213, by decide⟩,⟨44214, by decide⟩,⟨44215, by decide⟩,⟨44216, by decide⟩,⟨44217, by decide⟩,⟨44218, by decide⟩,⟨44219, by decide⟩,⟨44220, by decide⟩,⟨44221, by decide⟩,⟨44222, by decide⟩,⟨44223, by decide⟩,⟨44224, by decide⟩,⟨44225, by decide⟩,⟨44226, by decide⟩]
def part2 : List (Fin 77381) := [⟨44227, by decide⟩,⟨44228, by decide⟩,⟨44229, by decide⟩,⟨44230, by decide⟩,⟨44231, by decide⟩,⟨44232, by decide⟩,⟨44233, by decide⟩,⟨44234, by decide⟩,⟨44235, by decide⟩,⟨44236, by decide⟩,⟨44237, by decide⟩,⟨44238, by decide⟩,⟨44239, by decide⟩,⟨44240, by decide⟩,⟨44241, by decide⟩,⟨44242, by decide⟩]
def part3 : List (Fin 77381) := [⟨44243, by decide⟩,⟨44244, by decide⟩,⟨44245, by decide⟩,⟨44246, by decide⟩,⟨44247, by decide⟩,⟨44248, by decide⟩,⟨44249, by decide⟩,⟨44250, by decide⟩,⟨44251, by decide⟩,⟨44252, by decide⟩,⟨44253, by decide⟩,⟨44254, by decide⟩,⟨44255, by decide⟩,⟨44256, by decide⟩,⟨44257, by decide⟩,⟨44258, by decide⟩]
def part4 : List (Fin 77381) := [⟨44259, by decide⟩,⟨44260, by decide⟩,⟨44261, by decide⟩,⟨44262, by decide⟩,⟨44263, by decide⟩,⟨44264, by decide⟩,⟨44265, by decide⟩,⟨44266, by decide⟩,⟨44267, by decide⟩,⟨44268, by decide⟩,⟨44269, by decide⟩,⟨44270, by decide⟩,⟨44271, by decide⟩,⟨44272, by decide⟩,⟨44273, by decide⟩,⟨44274, by decide⟩]
def part5 : List (Fin 77381) := [⟨44275, by decide⟩,⟨44276, by decide⟩,⟨44277, by decide⟩,⟨44278, by decide⟩,⟨44279, by decide⟩,⟨44280, by decide⟩,⟨44281, by decide⟩,⟨44282, by decide⟩,⟨44283, by decide⟩,⟨44284, by decide⟩,⟨44285, by decide⟩,⟨44286, by decide⟩,⟨44287, by decide⟩,⟨44288, by decide⟩,⟨44289, by decide⟩,⟨44290, by decide⟩]
def part6 : List (Fin 77381) := [⟨44291, by decide⟩,⟨44292, by decide⟩,⟨44293, by decide⟩,⟨44294, by decide⟩,⟨44295, by decide⟩,⟨44296, by decide⟩,⟨44297, by decide⟩,⟨44298, by decide⟩,⟨44299, by decide⟩,⟨44300, by decide⟩,⟨44301, by decide⟩,⟨44302, by decide⟩,⟨44303, by decide⟩,⟨44304, by decide⟩,⟨44305, by decide⟩,⟨44306, by decide⟩]
def part7 : List (Fin 77381) := [⟨44307, by decide⟩,⟨44308, by decide⟩,⟨44309, by decide⟩,⟨44310, by decide⟩,⟨44311, by decide⟩,⟨44312, by decide⟩,⟨44313, by decide⟩,⟨44314, by decide⟩,⟨44315, by decide⟩,⟨44316, by decide⟩,⟨44317, by decide⟩,⟨44318, by decide⟩,⟨44319, by decide⟩,⟨44320, by decide⟩,⟨44321, by decide⟩,⟨44322, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44195 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44195 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44195
