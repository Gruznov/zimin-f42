import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N27_77237`: IDs 77237 … 77332

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 77237 96`, proved in 6 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N27_77237
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨77237, by decide⟩,⟨77238, by decide⟩,⟨77239, by decide⟩,⟨77240, by decide⟩,⟨77241, by decide⟩,⟨77242, by decide⟩,⟨77243, by decide⟩,⟨77244, by decide⟩,⟨77245, by decide⟩,⟨77246, by decide⟩,⟨77247, by decide⟩,⟨77248, by decide⟩,⟨77249, by decide⟩,⟨77250, by decide⟩,⟨77251, by decide⟩,⟨77252, by decide⟩]
def part1 : List (Fin 77381) := [⟨77253, by decide⟩,⟨77254, by decide⟩,⟨77255, by decide⟩,⟨77256, by decide⟩,⟨77257, by decide⟩,⟨77258, by decide⟩,⟨77259, by decide⟩,⟨77260, by decide⟩,⟨77261, by decide⟩,⟨77262, by decide⟩,⟨77263, by decide⟩,⟨77264, by decide⟩,⟨77265, by decide⟩,⟨77266, by decide⟩,⟨77267, by decide⟩,⟨77268, by decide⟩]
def part2 : List (Fin 77381) := [⟨77269, by decide⟩,⟨77270, by decide⟩,⟨77271, by decide⟩,⟨77272, by decide⟩,⟨77273, by decide⟩,⟨77274, by decide⟩,⟨77275, by decide⟩,⟨77276, by decide⟩,⟨77277, by decide⟩,⟨77278, by decide⟩,⟨77279, by decide⟩,⟨77280, by decide⟩,⟨77281, by decide⟩,⟨77282, by decide⟩,⟨77283, by decide⟩,⟨77284, by decide⟩]
def part3 : List (Fin 77381) := [⟨77285, by decide⟩,⟨77286, by decide⟩,⟨77287, by decide⟩,⟨77288, by decide⟩,⟨77289, by decide⟩,⟨77290, by decide⟩,⟨77291, by decide⟩,⟨77292, by decide⟩,⟨77293, by decide⟩,⟨77294, by decide⟩,⟨77295, by decide⟩,⟨77296, by decide⟩,⟨77297, by decide⟩,⟨77298, by decide⟩,⟨77299, by decide⟩,⟨77300, by decide⟩]
def part4 : List (Fin 77381) := [⟨77301, by decide⟩,⟨77302, by decide⟩,⟨77303, by decide⟩,⟨77304, by decide⟩,⟨77305, by decide⟩,⟨77306, by decide⟩,⟨77307, by decide⟩,⟨77308, by decide⟩,⟨77309, by decide⟩,⟨77310, by decide⟩,⟨77311, by decide⟩,⟨77312, by decide⟩,⟨77313, by decide⟩,⟨77314, by decide⟩,⟨77315, by decide⟩,⟨77316, by decide⟩]
def part5 : List (Fin 77381) := [⟨77317, by decide⟩,⟨77318, by decide⟩,⟨77319, by decide⟩,⟨77320, by decide⟩,⟨77321, by decide⟩,⟨77322, by decide⟩,⟨77323, by decide⟩,⟨77324, by decide⟩,⟨77325, by decide⟩,⟨77326, by decide⟩,⟨77327, by decide⟩,⟨77328, by decide⟩,⟨77329, by decide⟩,⟨77330, by decide⟩,⟨77331, by decide⟩,⟨77332, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([]))))))
theorem parts_exact : allParts = blockIds 77237 96 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 77237 96) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([]))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([])))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ ([]))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ ([])))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ ([]))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 ([])).mpr ⟨part5_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N27_77237
