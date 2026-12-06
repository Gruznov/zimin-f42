import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07343`: IDs 7343 … 7470

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7343 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07343
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7343, by decide⟩,⟨7344, by decide⟩,⟨7345, by decide⟩,⟨7346, by decide⟩,⟨7347, by decide⟩,⟨7348, by decide⟩,⟨7349, by decide⟩,⟨7350, by decide⟩,⟨7351, by decide⟩,⟨7352, by decide⟩,⟨7353, by decide⟩,⟨7354, by decide⟩,⟨7355, by decide⟩,⟨7356, by decide⟩,⟨7357, by decide⟩,⟨7358, by decide⟩]
def part1 : List (Fin 77381) := [⟨7359, by decide⟩,⟨7360, by decide⟩,⟨7361, by decide⟩,⟨7362, by decide⟩,⟨7363, by decide⟩,⟨7364, by decide⟩,⟨7365, by decide⟩,⟨7366, by decide⟩,⟨7367, by decide⟩,⟨7368, by decide⟩,⟨7369, by decide⟩,⟨7370, by decide⟩,⟨7371, by decide⟩,⟨7372, by decide⟩,⟨7373, by decide⟩,⟨7374, by decide⟩]
def part2 : List (Fin 77381) := [⟨7375, by decide⟩,⟨7376, by decide⟩,⟨7377, by decide⟩,⟨7378, by decide⟩,⟨7379, by decide⟩,⟨7380, by decide⟩,⟨7381, by decide⟩,⟨7382, by decide⟩,⟨7383, by decide⟩,⟨7384, by decide⟩,⟨7385, by decide⟩,⟨7386, by decide⟩,⟨7387, by decide⟩,⟨7388, by decide⟩,⟨7389, by decide⟩,⟨7390, by decide⟩]
def part3 : List (Fin 77381) := [⟨7391, by decide⟩,⟨7392, by decide⟩,⟨7393, by decide⟩,⟨7394, by decide⟩,⟨7395, by decide⟩,⟨7396, by decide⟩,⟨7397, by decide⟩,⟨7398, by decide⟩,⟨7399, by decide⟩,⟨7400, by decide⟩,⟨7401, by decide⟩,⟨7402, by decide⟩,⟨7403, by decide⟩,⟨7404, by decide⟩,⟨7405, by decide⟩,⟨7406, by decide⟩]
def part4 : List (Fin 77381) := [⟨7407, by decide⟩,⟨7408, by decide⟩,⟨7409, by decide⟩,⟨7410, by decide⟩,⟨7411, by decide⟩,⟨7412, by decide⟩,⟨7413, by decide⟩,⟨7414, by decide⟩,⟨7415, by decide⟩,⟨7416, by decide⟩,⟨7417, by decide⟩,⟨7418, by decide⟩,⟨7419, by decide⟩,⟨7420, by decide⟩,⟨7421, by decide⟩,⟨7422, by decide⟩]
def part5 : List (Fin 77381) := [⟨7423, by decide⟩,⟨7424, by decide⟩,⟨7425, by decide⟩,⟨7426, by decide⟩,⟨7427, by decide⟩,⟨7428, by decide⟩,⟨7429, by decide⟩,⟨7430, by decide⟩,⟨7431, by decide⟩,⟨7432, by decide⟩,⟨7433, by decide⟩,⟨7434, by decide⟩,⟨7435, by decide⟩,⟨7436, by decide⟩,⟨7437, by decide⟩,⟨7438, by decide⟩]
def part6 : List (Fin 77381) := [⟨7439, by decide⟩,⟨7440, by decide⟩,⟨7441, by decide⟩,⟨7442, by decide⟩,⟨7443, by decide⟩,⟨7444, by decide⟩,⟨7445, by decide⟩,⟨7446, by decide⟩,⟨7447, by decide⟩,⟨7448, by decide⟩,⟨7449, by decide⟩,⟨7450, by decide⟩,⟨7451, by decide⟩,⟨7452, by decide⟩,⟨7453, by decide⟩,⟨7454, by decide⟩]
def part7 : List (Fin 77381) := [⟨7455, by decide⟩,⟨7456, by decide⟩,⟨7457, by decide⟩,⟨7458, by decide⟩,⟨7459, by decide⟩,⟨7460, by decide⟩,⟨7461, by decide⟩,⟨7462, by decide⟩,⟨7463, by decide⟩,⟨7464, by decide⟩,⟨7465, by decide⟩,⟨7466, by decide⟩,⟨7467, by decide⟩,⟨7468, by decide⟩,⟨7469, by decide⟩,⟨7470, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7343 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7343 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07343
