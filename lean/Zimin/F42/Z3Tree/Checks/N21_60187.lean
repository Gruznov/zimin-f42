import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60187`: IDs 60187 … 60314

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60187 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60187
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60187, by decide⟩,⟨60188, by decide⟩,⟨60189, by decide⟩,⟨60190, by decide⟩,⟨60191, by decide⟩,⟨60192, by decide⟩,⟨60193, by decide⟩,⟨60194, by decide⟩,⟨60195, by decide⟩,⟨60196, by decide⟩,⟨60197, by decide⟩,⟨60198, by decide⟩,⟨60199, by decide⟩,⟨60200, by decide⟩,⟨60201, by decide⟩,⟨60202, by decide⟩]
def part1 : List (Fin 77381) := [⟨60203, by decide⟩,⟨60204, by decide⟩,⟨60205, by decide⟩,⟨60206, by decide⟩,⟨60207, by decide⟩,⟨60208, by decide⟩,⟨60209, by decide⟩,⟨60210, by decide⟩,⟨60211, by decide⟩,⟨60212, by decide⟩,⟨60213, by decide⟩,⟨60214, by decide⟩,⟨60215, by decide⟩,⟨60216, by decide⟩,⟨60217, by decide⟩,⟨60218, by decide⟩]
def part2 : List (Fin 77381) := [⟨60219, by decide⟩,⟨60220, by decide⟩,⟨60221, by decide⟩,⟨60222, by decide⟩,⟨60223, by decide⟩,⟨60224, by decide⟩,⟨60225, by decide⟩,⟨60226, by decide⟩,⟨60227, by decide⟩,⟨60228, by decide⟩,⟨60229, by decide⟩,⟨60230, by decide⟩,⟨60231, by decide⟩,⟨60232, by decide⟩,⟨60233, by decide⟩,⟨60234, by decide⟩]
def part3 : List (Fin 77381) := [⟨60235, by decide⟩,⟨60236, by decide⟩,⟨60237, by decide⟩,⟨60238, by decide⟩,⟨60239, by decide⟩,⟨60240, by decide⟩,⟨60241, by decide⟩,⟨60242, by decide⟩,⟨60243, by decide⟩,⟨60244, by decide⟩,⟨60245, by decide⟩,⟨60246, by decide⟩,⟨60247, by decide⟩,⟨60248, by decide⟩,⟨60249, by decide⟩,⟨60250, by decide⟩]
def part4 : List (Fin 77381) := [⟨60251, by decide⟩,⟨60252, by decide⟩,⟨60253, by decide⟩,⟨60254, by decide⟩,⟨60255, by decide⟩,⟨60256, by decide⟩,⟨60257, by decide⟩,⟨60258, by decide⟩,⟨60259, by decide⟩,⟨60260, by decide⟩,⟨60261, by decide⟩,⟨60262, by decide⟩,⟨60263, by decide⟩,⟨60264, by decide⟩,⟨60265, by decide⟩,⟨60266, by decide⟩]
def part5 : List (Fin 77381) := [⟨60267, by decide⟩,⟨60268, by decide⟩,⟨60269, by decide⟩,⟨60270, by decide⟩,⟨60271, by decide⟩,⟨60272, by decide⟩,⟨60273, by decide⟩,⟨60274, by decide⟩,⟨60275, by decide⟩,⟨60276, by decide⟩,⟨60277, by decide⟩,⟨60278, by decide⟩,⟨60279, by decide⟩,⟨60280, by decide⟩,⟨60281, by decide⟩,⟨60282, by decide⟩]
def part6 : List (Fin 77381) := [⟨60283, by decide⟩,⟨60284, by decide⟩,⟨60285, by decide⟩,⟨60286, by decide⟩,⟨60287, by decide⟩,⟨60288, by decide⟩,⟨60289, by decide⟩,⟨60290, by decide⟩,⟨60291, by decide⟩,⟨60292, by decide⟩,⟨60293, by decide⟩,⟨60294, by decide⟩,⟨60295, by decide⟩,⟨60296, by decide⟩,⟨60297, by decide⟩,⟨60298, by decide⟩]
def part7 : List (Fin 77381) := [⟨60299, by decide⟩,⟨60300, by decide⟩,⟨60301, by decide⟩,⟨60302, by decide⟩,⟨60303, by decide⟩,⟨60304, by decide⟩,⟨60305, by decide⟩,⟨60306, by decide⟩,⟨60307, by decide⟩,⟨60308, by decide⟩,⟨60309, by decide⟩,⟨60310, by decide⟩,⟨60311, by decide⟩,⟨60312, by decide⟩,⟨60313, by decide⟩,⟨60314, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60187 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60187 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60187
