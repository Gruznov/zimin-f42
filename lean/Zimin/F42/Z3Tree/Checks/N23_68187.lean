import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68187`: IDs 68187 … 68314

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68187 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68187
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68187, by decide⟩,⟨68188, by decide⟩,⟨68189, by decide⟩,⟨68190, by decide⟩,⟨68191, by decide⟩,⟨68192, by decide⟩,⟨68193, by decide⟩,⟨68194, by decide⟩,⟨68195, by decide⟩,⟨68196, by decide⟩,⟨68197, by decide⟩,⟨68198, by decide⟩,⟨68199, by decide⟩,⟨68200, by decide⟩,⟨68201, by decide⟩,⟨68202, by decide⟩]
def part1 : List (Fin 77381) := [⟨68203, by decide⟩,⟨68204, by decide⟩,⟨68205, by decide⟩,⟨68206, by decide⟩,⟨68207, by decide⟩,⟨68208, by decide⟩,⟨68209, by decide⟩,⟨68210, by decide⟩,⟨68211, by decide⟩,⟨68212, by decide⟩,⟨68213, by decide⟩,⟨68214, by decide⟩,⟨68215, by decide⟩,⟨68216, by decide⟩,⟨68217, by decide⟩,⟨68218, by decide⟩]
def part2 : List (Fin 77381) := [⟨68219, by decide⟩,⟨68220, by decide⟩,⟨68221, by decide⟩,⟨68222, by decide⟩,⟨68223, by decide⟩,⟨68224, by decide⟩,⟨68225, by decide⟩,⟨68226, by decide⟩,⟨68227, by decide⟩,⟨68228, by decide⟩,⟨68229, by decide⟩,⟨68230, by decide⟩,⟨68231, by decide⟩,⟨68232, by decide⟩,⟨68233, by decide⟩,⟨68234, by decide⟩]
def part3 : List (Fin 77381) := [⟨68235, by decide⟩,⟨68236, by decide⟩,⟨68237, by decide⟩,⟨68238, by decide⟩,⟨68239, by decide⟩,⟨68240, by decide⟩,⟨68241, by decide⟩,⟨68242, by decide⟩,⟨68243, by decide⟩,⟨68244, by decide⟩,⟨68245, by decide⟩,⟨68246, by decide⟩,⟨68247, by decide⟩,⟨68248, by decide⟩,⟨68249, by decide⟩,⟨68250, by decide⟩]
def part4 : List (Fin 77381) := [⟨68251, by decide⟩,⟨68252, by decide⟩,⟨68253, by decide⟩,⟨68254, by decide⟩,⟨68255, by decide⟩,⟨68256, by decide⟩,⟨68257, by decide⟩,⟨68258, by decide⟩,⟨68259, by decide⟩,⟨68260, by decide⟩,⟨68261, by decide⟩,⟨68262, by decide⟩,⟨68263, by decide⟩,⟨68264, by decide⟩,⟨68265, by decide⟩,⟨68266, by decide⟩]
def part5 : List (Fin 77381) := [⟨68267, by decide⟩,⟨68268, by decide⟩,⟨68269, by decide⟩,⟨68270, by decide⟩,⟨68271, by decide⟩,⟨68272, by decide⟩,⟨68273, by decide⟩,⟨68274, by decide⟩,⟨68275, by decide⟩,⟨68276, by decide⟩,⟨68277, by decide⟩,⟨68278, by decide⟩,⟨68279, by decide⟩,⟨68280, by decide⟩,⟨68281, by decide⟩,⟨68282, by decide⟩]
def part6 : List (Fin 77381) := [⟨68283, by decide⟩,⟨68284, by decide⟩,⟨68285, by decide⟩,⟨68286, by decide⟩,⟨68287, by decide⟩,⟨68288, by decide⟩,⟨68289, by decide⟩,⟨68290, by decide⟩,⟨68291, by decide⟩,⟨68292, by decide⟩,⟨68293, by decide⟩,⟨68294, by decide⟩,⟨68295, by decide⟩,⟨68296, by decide⟩,⟨68297, by decide⟩,⟨68298, by decide⟩]
def part7 : List (Fin 77381) := [⟨68299, by decide⟩,⟨68300, by decide⟩,⟨68301, by decide⟩,⟨68302, by decide⟩,⟨68303, by decide⟩,⟨68304, by decide⟩,⟨68305, by decide⟩,⟨68306, by decide⟩,⟨68307, by decide⟩,⟨68308, by decide⟩,⟨68309, by decide⟩,⟨68310, by decide⟩,⟨68311, by decide⟩,⟨68312, by decide⟩,⟨68313, by decide⟩,⟨68314, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68187 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68187 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68187
