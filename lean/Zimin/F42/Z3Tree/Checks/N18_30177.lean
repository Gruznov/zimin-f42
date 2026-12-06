import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30177`: IDs 30177 … 30304

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30177 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30177
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30177, by decide⟩,⟨30178, by decide⟩,⟨30179, by decide⟩,⟨30180, by decide⟩,⟨30181, by decide⟩,⟨30182, by decide⟩,⟨30183, by decide⟩,⟨30184, by decide⟩,⟨30185, by decide⟩,⟨30186, by decide⟩,⟨30187, by decide⟩,⟨30188, by decide⟩,⟨30189, by decide⟩,⟨30190, by decide⟩,⟨30191, by decide⟩,⟨30192, by decide⟩]
def part1 : List (Fin 77381) := [⟨30193, by decide⟩,⟨30194, by decide⟩,⟨30195, by decide⟩,⟨30196, by decide⟩,⟨30197, by decide⟩,⟨30198, by decide⟩,⟨30199, by decide⟩,⟨30200, by decide⟩,⟨30201, by decide⟩,⟨30202, by decide⟩,⟨30203, by decide⟩,⟨30204, by decide⟩,⟨30205, by decide⟩,⟨30206, by decide⟩,⟨30207, by decide⟩,⟨30208, by decide⟩]
def part2 : List (Fin 77381) := [⟨30209, by decide⟩,⟨30210, by decide⟩,⟨30211, by decide⟩,⟨30212, by decide⟩,⟨30213, by decide⟩,⟨30214, by decide⟩,⟨30215, by decide⟩,⟨30216, by decide⟩,⟨30217, by decide⟩,⟨30218, by decide⟩,⟨30219, by decide⟩,⟨30220, by decide⟩,⟨30221, by decide⟩,⟨30222, by decide⟩,⟨30223, by decide⟩,⟨30224, by decide⟩]
def part3 : List (Fin 77381) := [⟨30225, by decide⟩,⟨30226, by decide⟩,⟨30227, by decide⟩,⟨30228, by decide⟩,⟨30229, by decide⟩,⟨30230, by decide⟩,⟨30231, by decide⟩,⟨30232, by decide⟩,⟨30233, by decide⟩,⟨30234, by decide⟩,⟨30235, by decide⟩,⟨30236, by decide⟩,⟨30237, by decide⟩,⟨30238, by decide⟩,⟨30239, by decide⟩,⟨30240, by decide⟩]
def part4 : List (Fin 77381) := [⟨30241, by decide⟩,⟨30242, by decide⟩,⟨30243, by decide⟩,⟨30244, by decide⟩,⟨30245, by decide⟩,⟨30246, by decide⟩,⟨30247, by decide⟩,⟨30248, by decide⟩,⟨30249, by decide⟩,⟨30250, by decide⟩,⟨30251, by decide⟩,⟨30252, by decide⟩,⟨30253, by decide⟩,⟨30254, by decide⟩,⟨30255, by decide⟩,⟨30256, by decide⟩]
def part5 : List (Fin 77381) := [⟨30257, by decide⟩,⟨30258, by decide⟩,⟨30259, by decide⟩,⟨30260, by decide⟩,⟨30261, by decide⟩,⟨30262, by decide⟩,⟨30263, by decide⟩,⟨30264, by decide⟩,⟨30265, by decide⟩,⟨30266, by decide⟩,⟨30267, by decide⟩,⟨30268, by decide⟩,⟨30269, by decide⟩,⟨30270, by decide⟩,⟨30271, by decide⟩,⟨30272, by decide⟩]
def part6 : List (Fin 77381) := [⟨30273, by decide⟩,⟨30274, by decide⟩,⟨30275, by decide⟩,⟨30276, by decide⟩,⟨30277, by decide⟩,⟨30278, by decide⟩,⟨30279, by decide⟩,⟨30280, by decide⟩,⟨30281, by decide⟩,⟨30282, by decide⟩,⟨30283, by decide⟩,⟨30284, by decide⟩,⟨30285, by decide⟩,⟨30286, by decide⟩,⟨30287, by decide⟩,⟨30288, by decide⟩]
def part7 : List (Fin 77381) := [⟨30289, by decide⟩,⟨30290, by decide⟩,⟨30291, by decide⟩,⟨30292, by decide⟩,⟨30293, by decide⟩,⟨30294, by decide⟩,⟨30295, by decide⟩,⟨30296, by decide⟩,⟨30297, by decide⟩,⟨30298, by decide⟩,⟨30299, by decide⟩,⟨30300, by decide⟩,⟨30301, by decide⟩,⟨30302, by decide⟩,⟨30303, by decide⟩,⟨30304, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30177 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30177 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30177
