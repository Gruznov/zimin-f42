import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_12183`: IDs 12183 … 12310

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 12183 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_12183
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨12183, by decide⟩,⟨12184, by decide⟩,⟨12185, by decide⟩,⟨12186, by decide⟩,⟨12187, by decide⟩,⟨12188, by decide⟩,⟨12189, by decide⟩,⟨12190, by decide⟩,⟨12191, by decide⟩,⟨12192, by decide⟩,⟨12193, by decide⟩,⟨12194, by decide⟩,⟨12195, by decide⟩,⟨12196, by decide⟩,⟨12197, by decide⟩,⟨12198, by decide⟩]
def part1 : List (Fin 77381) := [⟨12199, by decide⟩,⟨12200, by decide⟩,⟨12201, by decide⟩,⟨12202, by decide⟩,⟨12203, by decide⟩,⟨12204, by decide⟩,⟨12205, by decide⟩,⟨12206, by decide⟩,⟨12207, by decide⟩,⟨12208, by decide⟩,⟨12209, by decide⟩,⟨12210, by decide⟩,⟨12211, by decide⟩,⟨12212, by decide⟩,⟨12213, by decide⟩,⟨12214, by decide⟩]
def part2 : List (Fin 77381) := [⟨12215, by decide⟩,⟨12216, by decide⟩,⟨12217, by decide⟩,⟨12218, by decide⟩,⟨12219, by decide⟩,⟨12220, by decide⟩,⟨12221, by decide⟩,⟨12222, by decide⟩,⟨12223, by decide⟩,⟨12224, by decide⟩,⟨12225, by decide⟩,⟨12226, by decide⟩,⟨12227, by decide⟩,⟨12228, by decide⟩,⟨12229, by decide⟩,⟨12230, by decide⟩]
def part3 : List (Fin 77381) := [⟨12231, by decide⟩,⟨12232, by decide⟩,⟨12233, by decide⟩,⟨12234, by decide⟩,⟨12235, by decide⟩,⟨12236, by decide⟩,⟨12237, by decide⟩,⟨12238, by decide⟩,⟨12239, by decide⟩,⟨12240, by decide⟩,⟨12241, by decide⟩,⟨12242, by decide⟩,⟨12243, by decide⟩,⟨12244, by decide⟩,⟨12245, by decide⟩,⟨12246, by decide⟩]
def part4 : List (Fin 77381) := [⟨12247, by decide⟩,⟨12248, by decide⟩,⟨12249, by decide⟩,⟨12250, by decide⟩,⟨12251, by decide⟩,⟨12252, by decide⟩,⟨12253, by decide⟩,⟨12254, by decide⟩,⟨12255, by decide⟩,⟨12256, by decide⟩,⟨12257, by decide⟩,⟨12258, by decide⟩,⟨12259, by decide⟩,⟨12260, by decide⟩,⟨12261, by decide⟩,⟨12262, by decide⟩]
def part5 : List (Fin 77381) := [⟨12263, by decide⟩,⟨12264, by decide⟩,⟨12265, by decide⟩,⟨12266, by decide⟩,⟨12267, by decide⟩,⟨12268, by decide⟩,⟨12269, by decide⟩,⟨12270, by decide⟩,⟨12271, by decide⟩,⟨12272, by decide⟩,⟨12273, by decide⟩,⟨12274, by decide⟩,⟨12275, by decide⟩,⟨12276, by decide⟩,⟨12277, by decide⟩,⟨12278, by decide⟩]
def part6 : List (Fin 77381) := [⟨12279, by decide⟩,⟨12280, by decide⟩,⟨12281, by decide⟩,⟨12282, by decide⟩,⟨12283, by decide⟩,⟨12284, by decide⟩,⟨12285, by decide⟩,⟨12286, by decide⟩,⟨12287, by decide⟩,⟨12288, by decide⟩,⟨12289, by decide⟩,⟨12290, by decide⟩,⟨12291, by decide⟩,⟨12292, by decide⟩,⟨12293, by decide⟩,⟨12294, by decide⟩]
def part7 : List (Fin 77381) := [⟨12295, by decide⟩,⟨12296, by decide⟩,⟨12297, by decide⟩,⟨12298, by decide⟩,⟨12299, by decide⟩,⟨12300, by decide⟩,⟨12301, by decide⟩,⟨12302, by decide⟩,⟨12303, by decide⟩,⟨12304, by decide⟩,⟨12305, by decide⟩,⟨12306, by decide⟩,⟨12307, by decide⟩,⟨12308, by decide⟩,⟨12309, by decide⟩,⟨12310, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 12183 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 12183 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_12183
