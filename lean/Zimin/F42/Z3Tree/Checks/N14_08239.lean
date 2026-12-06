import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08239`: IDs 8239 … 8366

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8239 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08239
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8239, by decide⟩,⟨8240, by decide⟩,⟨8241, by decide⟩,⟨8242, by decide⟩,⟨8243, by decide⟩,⟨8244, by decide⟩,⟨8245, by decide⟩,⟨8246, by decide⟩,⟨8247, by decide⟩,⟨8248, by decide⟩,⟨8249, by decide⟩,⟨8250, by decide⟩,⟨8251, by decide⟩,⟨8252, by decide⟩,⟨8253, by decide⟩,⟨8254, by decide⟩]
def part1 : List (Fin 77381) := [⟨8255, by decide⟩,⟨8256, by decide⟩,⟨8257, by decide⟩,⟨8258, by decide⟩,⟨8259, by decide⟩,⟨8260, by decide⟩,⟨8261, by decide⟩,⟨8262, by decide⟩,⟨8263, by decide⟩,⟨8264, by decide⟩,⟨8265, by decide⟩,⟨8266, by decide⟩,⟨8267, by decide⟩,⟨8268, by decide⟩,⟨8269, by decide⟩,⟨8270, by decide⟩]
def part2 : List (Fin 77381) := [⟨8271, by decide⟩,⟨8272, by decide⟩,⟨8273, by decide⟩,⟨8274, by decide⟩,⟨8275, by decide⟩,⟨8276, by decide⟩,⟨8277, by decide⟩,⟨8278, by decide⟩,⟨8279, by decide⟩,⟨8280, by decide⟩,⟨8281, by decide⟩,⟨8282, by decide⟩,⟨8283, by decide⟩,⟨8284, by decide⟩,⟨8285, by decide⟩,⟨8286, by decide⟩]
def part3 : List (Fin 77381) := [⟨8287, by decide⟩,⟨8288, by decide⟩,⟨8289, by decide⟩,⟨8290, by decide⟩,⟨8291, by decide⟩,⟨8292, by decide⟩,⟨8293, by decide⟩,⟨8294, by decide⟩,⟨8295, by decide⟩,⟨8296, by decide⟩,⟨8297, by decide⟩,⟨8298, by decide⟩,⟨8299, by decide⟩,⟨8300, by decide⟩,⟨8301, by decide⟩,⟨8302, by decide⟩]
def part4 : List (Fin 77381) := [⟨8303, by decide⟩,⟨8304, by decide⟩,⟨8305, by decide⟩,⟨8306, by decide⟩,⟨8307, by decide⟩,⟨8308, by decide⟩,⟨8309, by decide⟩,⟨8310, by decide⟩,⟨8311, by decide⟩,⟨8312, by decide⟩,⟨8313, by decide⟩,⟨8314, by decide⟩,⟨8315, by decide⟩,⟨8316, by decide⟩,⟨8317, by decide⟩,⟨8318, by decide⟩]
def part5 : List (Fin 77381) := [⟨8319, by decide⟩,⟨8320, by decide⟩,⟨8321, by decide⟩,⟨8322, by decide⟩,⟨8323, by decide⟩,⟨8324, by decide⟩,⟨8325, by decide⟩,⟨8326, by decide⟩,⟨8327, by decide⟩,⟨8328, by decide⟩,⟨8329, by decide⟩,⟨8330, by decide⟩,⟨8331, by decide⟩,⟨8332, by decide⟩,⟨8333, by decide⟩,⟨8334, by decide⟩]
def part6 : List (Fin 77381) := [⟨8335, by decide⟩,⟨8336, by decide⟩,⟨8337, by decide⟩,⟨8338, by decide⟩,⟨8339, by decide⟩,⟨8340, by decide⟩,⟨8341, by decide⟩,⟨8342, by decide⟩,⟨8343, by decide⟩,⟨8344, by decide⟩,⟨8345, by decide⟩,⟨8346, by decide⟩,⟨8347, by decide⟩,⟨8348, by decide⟩,⟨8349, by decide⟩,⟨8350, by decide⟩]
def part7 : List (Fin 77381) := [⟨8351, by decide⟩,⟨8352, by decide⟩,⟨8353, by decide⟩,⟨8354, by decide⟩,⟨8355, by decide⟩,⟨8356, by decide⟩,⟨8357, by decide⟩,⟨8358, by decide⟩,⟨8359, by decide⟩,⟨8360, by decide⟩,⟨8361, by decide⟩,⟨8362, by decide⟩,⟨8363, by decide⟩,⟨8364, by decide⟩,⟨8365, by decide⟩,⟨8366, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8239 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8239 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08239
