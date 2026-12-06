import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39203`: IDs 39203 … 39330

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39203 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39203
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39203, by decide⟩,⟨39204, by decide⟩,⟨39205, by decide⟩,⟨39206, by decide⟩,⟨39207, by decide⟩,⟨39208, by decide⟩,⟨39209, by decide⟩,⟨39210, by decide⟩,⟨39211, by decide⟩,⟨39212, by decide⟩,⟨39213, by decide⟩,⟨39214, by decide⟩,⟨39215, by decide⟩,⟨39216, by decide⟩,⟨39217, by decide⟩,⟨39218, by decide⟩]
def part1 : List (Fin 77381) := [⟨39219, by decide⟩,⟨39220, by decide⟩,⟨39221, by decide⟩,⟨39222, by decide⟩,⟨39223, by decide⟩,⟨39224, by decide⟩,⟨39225, by decide⟩,⟨39226, by decide⟩,⟨39227, by decide⟩,⟨39228, by decide⟩,⟨39229, by decide⟩,⟨39230, by decide⟩,⟨39231, by decide⟩,⟨39232, by decide⟩,⟨39233, by decide⟩,⟨39234, by decide⟩]
def part2 : List (Fin 77381) := [⟨39235, by decide⟩,⟨39236, by decide⟩,⟨39237, by decide⟩,⟨39238, by decide⟩,⟨39239, by decide⟩,⟨39240, by decide⟩,⟨39241, by decide⟩,⟨39242, by decide⟩,⟨39243, by decide⟩,⟨39244, by decide⟩,⟨39245, by decide⟩,⟨39246, by decide⟩,⟨39247, by decide⟩,⟨39248, by decide⟩,⟨39249, by decide⟩,⟨39250, by decide⟩]
def part3 : List (Fin 77381) := [⟨39251, by decide⟩,⟨39252, by decide⟩,⟨39253, by decide⟩,⟨39254, by decide⟩,⟨39255, by decide⟩,⟨39256, by decide⟩,⟨39257, by decide⟩,⟨39258, by decide⟩,⟨39259, by decide⟩,⟨39260, by decide⟩,⟨39261, by decide⟩,⟨39262, by decide⟩,⟨39263, by decide⟩,⟨39264, by decide⟩,⟨39265, by decide⟩,⟨39266, by decide⟩]
def part4 : List (Fin 77381) := [⟨39267, by decide⟩,⟨39268, by decide⟩,⟨39269, by decide⟩,⟨39270, by decide⟩,⟨39271, by decide⟩,⟨39272, by decide⟩,⟨39273, by decide⟩,⟨39274, by decide⟩,⟨39275, by decide⟩,⟨39276, by decide⟩,⟨39277, by decide⟩,⟨39278, by decide⟩,⟨39279, by decide⟩,⟨39280, by decide⟩,⟨39281, by decide⟩,⟨39282, by decide⟩]
def part5 : List (Fin 77381) := [⟨39283, by decide⟩,⟨39284, by decide⟩,⟨39285, by decide⟩,⟨39286, by decide⟩,⟨39287, by decide⟩,⟨39288, by decide⟩,⟨39289, by decide⟩,⟨39290, by decide⟩,⟨39291, by decide⟩,⟨39292, by decide⟩,⟨39293, by decide⟩,⟨39294, by decide⟩,⟨39295, by decide⟩,⟨39296, by decide⟩,⟨39297, by decide⟩,⟨39298, by decide⟩]
def part6 : List (Fin 77381) := [⟨39299, by decide⟩,⟨39300, by decide⟩,⟨39301, by decide⟩,⟨39302, by decide⟩,⟨39303, by decide⟩,⟨39304, by decide⟩,⟨39305, by decide⟩,⟨39306, by decide⟩,⟨39307, by decide⟩,⟨39308, by decide⟩,⟨39309, by decide⟩,⟨39310, by decide⟩,⟨39311, by decide⟩,⟨39312, by decide⟩,⟨39313, by decide⟩,⟨39314, by decide⟩]
def part7 : List (Fin 77381) := [⟨39315, by decide⟩,⟨39316, by decide⟩,⟨39317, by decide⟩,⟨39318, by decide⟩,⟨39319, by decide⟩,⟨39320, by decide⟩,⟨39321, by decide⟩,⟨39322, by decide⟩,⟨39323, by decide⟩,⟨39324, by decide⟩,⟨39325, by decide⟩,⟨39326, by decide⟩,⟨39327, by decide⟩,⟨39328, by decide⟩,⟨39329, by decide⟩,⟨39330, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39203 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39203 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39203
