import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45219`: IDs 45219 … 45346

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45219 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45219
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45219, by decide⟩,⟨45220, by decide⟩,⟨45221, by decide⟩,⟨45222, by decide⟩,⟨45223, by decide⟩,⟨45224, by decide⟩,⟨45225, by decide⟩,⟨45226, by decide⟩,⟨45227, by decide⟩,⟨45228, by decide⟩,⟨45229, by decide⟩,⟨45230, by decide⟩,⟨45231, by decide⟩,⟨45232, by decide⟩,⟨45233, by decide⟩,⟨45234, by decide⟩]
def part1 : List (Fin 77381) := [⟨45235, by decide⟩,⟨45236, by decide⟩,⟨45237, by decide⟩,⟨45238, by decide⟩,⟨45239, by decide⟩,⟨45240, by decide⟩,⟨45241, by decide⟩,⟨45242, by decide⟩,⟨45243, by decide⟩,⟨45244, by decide⟩,⟨45245, by decide⟩,⟨45246, by decide⟩,⟨45247, by decide⟩,⟨45248, by decide⟩,⟨45249, by decide⟩,⟨45250, by decide⟩]
def part2 : List (Fin 77381) := [⟨45251, by decide⟩,⟨45252, by decide⟩,⟨45253, by decide⟩,⟨45254, by decide⟩,⟨45255, by decide⟩,⟨45256, by decide⟩,⟨45257, by decide⟩,⟨45258, by decide⟩,⟨45259, by decide⟩,⟨45260, by decide⟩,⟨45261, by decide⟩,⟨45262, by decide⟩,⟨45263, by decide⟩,⟨45264, by decide⟩,⟨45265, by decide⟩,⟨45266, by decide⟩]
def part3 : List (Fin 77381) := [⟨45267, by decide⟩,⟨45268, by decide⟩,⟨45269, by decide⟩,⟨45270, by decide⟩,⟨45271, by decide⟩,⟨45272, by decide⟩,⟨45273, by decide⟩,⟨45274, by decide⟩,⟨45275, by decide⟩,⟨45276, by decide⟩,⟨45277, by decide⟩,⟨45278, by decide⟩,⟨45279, by decide⟩,⟨45280, by decide⟩,⟨45281, by decide⟩,⟨45282, by decide⟩]
def part4 : List (Fin 77381) := [⟨45283, by decide⟩,⟨45284, by decide⟩,⟨45285, by decide⟩,⟨45286, by decide⟩,⟨45287, by decide⟩,⟨45288, by decide⟩,⟨45289, by decide⟩,⟨45290, by decide⟩,⟨45291, by decide⟩,⟨45292, by decide⟩,⟨45293, by decide⟩,⟨45294, by decide⟩,⟨45295, by decide⟩,⟨45296, by decide⟩,⟨45297, by decide⟩,⟨45298, by decide⟩]
def part5 : List (Fin 77381) := [⟨45299, by decide⟩,⟨45300, by decide⟩,⟨45301, by decide⟩,⟨45302, by decide⟩,⟨45303, by decide⟩,⟨45304, by decide⟩,⟨45305, by decide⟩,⟨45306, by decide⟩,⟨45307, by decide⟩,⟨45308, by decide⟩,⟨45309, by decide⟩,⟨45310, by decide⟩,⟨45311, by decide⟩,⟨45312, by decide⟩,⟨45313, by decide⟩,⟨45314, by decide⟩]
def part6 : List (Fin 77381) := [⟨45315, by decide⟩,⟨45316, by decide⟩,⟨45317, by decide⟩,⟨45318, by decide⟩,⟨45319, by decide⟩,⟨45320, by decide⟩,⟨45321, by decide⟩,⟨45322, by decide⟩,⟨45323, by decide⟩,⟨45324, by decide⟩,⟨45325, by decide⟩,⟨45326, by decide⟩,⟨45327, by decide⟩,⟨45328, by decide⟩,⟨45329, by decide⟩,⟨45330, by decide⟩]
def part7 : List (Fin 77381) := [⟨45331, by decide⟩,⟨45332, by decide⟩,⟨45333, by decide⟩,⟨45334, by decide⟩,⟨45335, by decide⟩,⟨45336, by decide⟩,⟨45337, by decide⟩,⟨45338, by decide⟩,⟨45339, by decide⟩,⟨45340, by decide⟩,⟨45341, by decide⟩,⟨45342, by decide⟩,⟨45343, by decide⟩,⟨45344, by decide⟩,⟨45345, by decide⟩,⟨45346, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45219 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45219 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45219
