import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07215`: IDs 7215 … 7342

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7215 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07215
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7215, by decide⟩,⟨7216, by decide⟩,⟨7217, by decide⟩,⟨7218, by decide⟩,⟨7219, by decide⟩,⟨7220, by decide⟩,⟨7221, by decide⟩,⟨7222, by decide⟩,⟨7223, by decide⟩,⟨7224, by decide⟩,⟨7225, by decide⟩,⟨7226, by decide⟩,⟨7227, by decide⟩,⟨7228, by decide⟩,⟨7229, by decide⟩,⟨7230, by decide⟩]
def part1 : List (Fin 77381) := [⟨7231, by decide⟩,⟨7232, by decide⟩,⟨7233, by decide⟩,⟨7234, by decide⟩,⟨7235, by decide⟩,⟨7236, by decide⟩,⟨7237, by decide⟩,⟨7238, by decide⟩,⟨7239, by decide⟩,⟨7240, by decide⟩,⟨7241, by decide⟩,⟨7242, by decide⟩,⟨7243, by decide⟩,⟨7244, by decide⟩,⟨7245, by decide⟩,⟨7246, by decide⟩]
def part2 : List (Fin 77381) := [⟨7247, by decide⟩,⟨7248, by decide⟩,⟨7249, by decide⟩,⟨7250, by decide⟩,⟨7251, by decide⟩,⟨7252, by decide⟩,⟨7253, by decide⟩,⟨7254, by decide⟩,⟨7255, by decide⟩,⟨7256, by decide⟩,⟨7257, by decide⟩,⟨7258, by decide⟩,⟨7259, by decide⟩,⟨7260, by decide⟩,⟨7261, by decide⟩,⟨7262, by decide⟩]
def part3 : List (Fin 77381) := [⟨7263, by decide⟩,⟨7264, by decide⟩,⟨7265, by decide⟩,⟨7266, by decide⟩,⟨7267, by decide⟩,⟨7268, by decide⟩,⟨7269, by decide⟩,⟨7270, by decide⟩,⟨7271, by decide⟩,⟨7272, by decide⟩,⟨7273, by decide⟩,⟨7274, by decide⟩,⟨7275, by decide⟩,⟨7276, by decide⟩,⟨7277, by decide⟩,⟨7278, by decide⟩]
def part4 : List (Fin 77381) := [⟨7279, by decide⟩,⟨7280, by decide⟩,⟨7281, by decide⟩,⟨7282, by decide⟩,⟨7283, by decide⟩,⟨7284, by decide⟩,⟨7285, by decide⟩,⟨7286, by decide⟩,⟨7287, by decide⟩,⟨7288, by decide⟩,⟨7289, by decide⟩,⟨7290, by decide⟩,⟨7291, by decide⟩,⟨7292, by decide⟩,⟨7293, by decide⟩,⟨7294, by decide⟩]
def part5 : List (Fin 77381) := [⟨7295, by decide⟩,⟨7296, by decide⟩,⟨7297, by decide⟩,⟨7298, by decide⟩,⟨7299, by decide⟩,⟨7300, by decide⟩,⟨7301, by decide⟩,⟨7302, by decide⟩,⟨7303, by decide⟩,⟨7304, by decide⟩,⟨7305, by decide⟩,⟨7306, by decide⟩,⟨7307, by decide⟩,⟨7308, by decide⟩,⟨7309, by decide⟩,⟨7310, by decide⟩]
def part6 : List (Fin 77381) := [⟨7311, by decide⟩,⟨7312, by decide⟩,⟨7313, by decide⟩,⟨7314, by decide⟩,⟨7315, by decide⟩,⟨7316, by decide⟩,⟨7317, by decide⟩,⟨7318, by decide⟩,⟨7319, by decide⟩,⟨7320, by decide⟩,⟨7321, by decide⟩,⟨7322, by decide⟩,⟨7323, by decide⟩,⟨7324, by decide⟩,⟨7325, by decide⟩,⟨7326, by decide⟩]
def part7 : List (Fin 77381) := [⟨7327, by decide⟩,⟨7328, by decide⟩,⟨7329, by decide⟩,⟨7330, by decide⟩,⟨7331, by decide⟩,⟨7332, by decide⟩,⟨7333, by decide⟩,⟨7334, by decide⟩,⟨7335, by decide⟩,⟨7336, by decide⟩,⟨7337, by decide⟩,⟨7338, by decide⟩,⟨7339, by decide⟩,⟨7340, by decide⟩,⟨7341, by decide⟩,⟨7342, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7215 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7215 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07215
