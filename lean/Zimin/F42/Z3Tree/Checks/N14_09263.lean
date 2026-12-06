import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09263`: IDs 9263 … 9390

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9263 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09263
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9263, by decide⟩,⟨9264, by decide⟩,⟨9265, by decide⟩,⟨9266, by decide⟩,⟨9267, by decide⟩,⟨9268, by decide⟩,⟨9269, by decide⟩,⟨9270, by decide⟩,⟨9271, by decide⟩,⟨9272, by decide⟩,⟨9273, by decide⟩,⟨9274, by decide⟩,⟨9275, by decide⟩,⟨9276, by decide⟩,⟨9277, by decide⟩,⟨9278, by decide⟩]
def part1 : List (Fin 77381) := [⟨9279, by decide⟩,⟨9280, by decide⟩,⟨9281, by decide⟩,⟨9282, by decide⟩,⟨9283, by decide⟩,⟨9284, by decide⟩,⟨9285, by decide⟩,⟨9286, by decide⟩,⟨9287, by decide⟩,⟨9288, by decide⟩,⟨9289, by decide⟩,⟨9290, by decide⟩,⟨9291, by decide⟩,⟨9292, by decide⟩,⟨9293, by decide⟩,⟨9294, by decide⟩]
def part2 : List (Fin 77381) := [⟨9295, by decide⟩,⟨9296, by decide⟩,⟨9297, by decide⟩,⟨9298, by decide⟩,⟨9299, by decide⟩,⟨9300, by decide⟩,⟨9301, by decide⟩,⟨9302, by decide⟩,⟨9303, by decide⟩,⟨9304, by decide⟩,⟨9305, by decide⟩,⟨9306, by decide⟩,⟨9307, by decide⟩,⟨9308, by decide⟩,⟨9309, by decide⟩,⟨9310, by decide⟩]
def part3 : List (Fin 77381) := [⟨9311, by decide⟩,⟨9312, by decide⟩,⟨9313, by decide⟩,⟨9314, by decide⟩,⟨9315, by decide⟩,⟨9316, by decide⟩,⟨9317, by decide⟩,⟨9318, by decide⟩,⟨9319, by decide⟩,⟨9320, by decide⟩,⟨9321, by decide⟩,⟨9322, by decide⟩,⟨9323, by decide⟩,⟨9324, by decide⟩,⟨9325, by decide⟩,⟨9326, by decide⟩]
def part4 : List (Fin 77381) := [⟨9327, by decide⟩,⟨9328, by decide⟩,⟨9329, by decide⟩,⟨9330, by decide⟩,⟨9331, by decide⟩,⟨9332, by decide⟩,⟨9333, by decide⟩,⟨9334, by decide⟩,⟨9335, by decide⟩,⟨9336, by decide⟩,⟨9337, by decide⟩,⟨9338, by decide⟩,⟨9339, by decide⟩,⟨9340, by decide⟩,⟨9341, by decide⟩,⟨9342, by decide⟩]
def part5 : List (Fin 77381) := [⟨9343, by decide⟩,⟨9344, by decide⟩,⟨9345, by decide⟩,⟨9346, by decide⟩,⟨9347, by decide⟩,⟨9348, by decide⟩,⟨9349, by decide⟩,⟨9350, by decide⟩,⟨9351, by decide⟩,⟨9352, by decide⟩,⟨9353, by decide⟩,⟨9354, by decide⟩,⟨9355, by decide⟩,⟨9356, by decide⟩,⟨9357, by decide⟩,⟨9358, by decide⟩]
def part6 : List (Fin 77381) := [⟨9359, by decide⟩,⟨9360, by decide⟩,⟨9361, by decide⟩,⟨9362, by decide⟩,⟨9363, by decide⟩,⟨9364, by decide⟩,⟨9365, by decide⟩,⟨9366, by decide⟩,⟨9367, by decide⟩,⟨9368, by decide⟩,⟨9369, by decide⟩,⟨9370, by decide⟩,⟨9371, by decide⟩,⟨9372, by decide⟩,⟨9373, by decide⟩,⟨9374, by decide⟩]
def part7 : List (Fin 77381) := [⟨9375, by decide⟩,⟨9376, by decide⟩,⟨9377, by decide⟩,⟨9378, by decide⟩,⟨9379, by decide⟩,⟨9380, by decide⟩,⟨9381, by decide⟩,⟨9382, by decide⟩,⟨9383, by decide⟩,⟨9384, by decide⟩,⟨9385, by decide⟩,⟨9386, by decide⟩,⟨9387, by decide⟩,⟨9388, by decide⟩,⟨9389, by decide⟩,⟨9390, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9263 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9263 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09263
