import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69211`: IDs 69211 … 69338

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69211 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69211
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69211, by decide⟩,⟨69212, by decide⟩,⟨69213, by decide⟩,⟨69214, by decide⟩,⟨69215, by decide⟩,⟨69216, by decide⟩,⟨69217, by decide⟩,⟨69218, by decide⟩,⟨69219, by decide⟩,⟨69220, by decide⟩,⟨69221, by decide⟩,⟨69222, by decide⟩,⟨69223, by decide⟩,⟨69224, by decide⟩,⟨69225, by decide⟩,⟨69226, by decide⟩]
def part1 : List (Fin 77381) := [⟨69227, by decide⟩,⟨69228, by decide⟩,⟨69229, by decide⟩,⟨69230, by decide⟩,⟨69231, by decide⟩,⟨69232, by decide⟩,⟨69233, by decide⟩,⟨69234, by decide⟩,⟨69235, by decide⟩,⟨69236, by decide⟩,⟨69237, by decide⟩,⟨69238, by decide⟩,⟨69239, by decide⟩,⟨69240, by decide⟩,⟨69241, by decide⟩,⟨69242, by decide⟩]
def part2 : List (Fin 77381) := [⟨69243, by decide⟩,⟨69244, by decide⟩,⟨69245, by decide⟩,⟨69246, by decide⟩,⟨69247, by decide⟩,⟨69248, by decide⟩,⟨69249, by decide⟩,⟨69250, by decide⟩,⟨69251, by decide⟩,⟨69252, by decide⟩,⟨69253, by decide⟩,⟨69254, by decide⟩,⟨69255, by decide⟩,⟨69256, by decide⟩,⟨69257, by decide⟩,⟨69258, by decide⟩]
def part3 : List (Fin 77381) := [⟨69259, by decide⟩,⟨69260, by decide⟩,⟨69261, by decide⟩,⟨69262, by decide⟩,⟨69263, by decide⟩,⟨69264, by decide⟩,⟨69265, by decide⟩,⟨69266, by decide⟩,⟨69267, by decide⟩,⟨69268, by decide⟩,⟨69269, by decide⟩,⟨69270, by decide⟩,⟨69271, by decide⟩,⟨69272, by decide⟩,⟨69273, by decide⟩,⟨69274, by decide⟩]
def part4 : List (Fin 77381) := [⟨69275, by decide⟩,⟨69276, by decide⟩,⟨69277, by decide⟩,⟨69278, by decide⟩,⟨69279, by decide⟩,⟨69280, by decide⟩,⟨69281, by decide⟩,⟨69282, by decide⟩,⟨69283, by decide⟩,⟨69284, by decide⟩,⟨69285, by decide⟩,⟨69286, by decide⟩,⟨69287, by decide⟩,⟨69288, by decide⟩,⟨69289, by decide⟩,⟨69290, by decide⟩]
def part5 : List (Fin 77381) := [⟨69291, by decide⟩,⟨69292, by decide⟩,⟨69293, by decide⟩,⟨69294, by decide⟩,⟨69295, by decide⟩,⟨69296, by decide⟩,⟨69297, by decide⟩,⟨69298, by decide⟩,⟨69299, by decide⟩,⟨69300, by decide⟩,⟨69301, by decide⟩,⟨69302, by decide⟩,⟨69303, by decide⟩,⟨69304, by decide⟩,⟨69305, by decide⟩,⟨69306, by decide⟩]
def part6 : List (Fin 77381) := [⟨69307, by decide⟩,⟨69308, by decide⟩,⟨69309, by decide⟩,⟨69310, by decide⟩,⟨69311, by decide⟩,⟨69312, by decide⟩,⟨69313, by decide⟩,⟨69314, by decide⟩,⟨69315, by decide⟩,⟨69316, by decide⟩,⟨69317, by decide⟩,⟨69318, by decide⟩,⟨69319, by decide⟩,⟨69320, by decide⟩,⟨69321, by decide⟩,⟨69322, by decide⟩]
def part7 : List (Fin 77381) := [⟨69323, by decide⟩,⟨69324, by decide⟩,⟨69325, by decide⟩,⟨69326, by decide⟩,⟨69327, by decide⟩,⟨69328, by decide⟩,⟨69329, by decide⟩,⟨69330, by decide⟩,⟨69331, by decide⟩,⟨69332, by decide⟩,⟨69333, by decide⟩,⟨69334, by decide⟩,⟨69335, by decide⟩,⟨69336, by decide⟩,⟨69337, by decide⟩,⟨69338, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69211 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69211 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69211
