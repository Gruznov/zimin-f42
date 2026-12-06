import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38179`: IDs 38179 … 38306

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38179 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38179
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38179, by decide⟩,⟨38180, by decide⟩,⟨38181, by decide⟩,⟨38182, by decide⟩,⟨38183, by decide⟩,⟨38184, by decide⟩,⟨38185, by decide⟩,⟨38186, by decide⟩,⟨38187, by decide⟩,⟨38188, by decide⟩,⟨38189, by decide⟩,⟨38190, by decide⟩,⟨38191, by decide⟩,⟨38192, by decide⟩,⟨38193, by decide⟩,⟨38194, by decide⟩]
def part1 : List (Fin 77381) := [⟨38195, by decide⟩,⟨38196, by decide⟩,⟨38197, by decide⟩,⟨38198, by decide⟩,⟨38199, by decide⟩,⟨38200, by decide⟩,⟨38201, by decide⟩,⟨38202, by decide⟩,⟨38203, by decide⟩,⟨38204, by decide⟩,⟨38205, by decide⟩,⟨38206, by decide⟩,⟨38207, by decide⟩,⟨38208, by decide⟩,⟨38209, by decide⟩,⟨38210, by decide⟩]
def part2 : List (Fin 77381) := [⟨38211, by decide⟩,⟨38212, by decide⟩,⟨38213, by decide⟩,⟨38214, by decide⟩,⟨38215, by decide⟩,⟨38216, by decide⟩,⟨38217, by decide⟩,⟨38218, by decide⟩,⟨38219, by decide⟩,⟨38220, by decide⟩,⟨38221, by decide⟩,⟨38222, by decide⟩,⟨38223, by decide⟩,⟨38224, by decide⟩,⟨38225, by decide⟩,⟨38226, by decide⟩]
def part3 : List (Fin 77381) := [⟨38227, by decide⟩,⟨38228, by decide⟩,⟨38229, by decide⟩,⟨38230, by decide⟩,⟨38231, by decide⟩,⟨38232, by decide⟩,⟨38233, by decide⟩,⟨38234, by decide⟩,⟨38235, by decide⟩,⟨38236, by decide⟩,⟨38237, by decide⟩,⟨38238, by decide⟩,⟨38239, by decide⟩,⟨38240, by decide⟩,⟨38241, by decide⟩,⟨38242, by decide⟩]
def part4 : List (Fin 77381) := [⟨38243, by decide⟩,⟨38244, by decide⟩,⟨38245, by decide⟩,⟨38246, by decide⟩,⟨38247, by decide⟩,⟨38248, by decide⟩,⟨38249, by decide⟩,⟨38250, by decide⟩,⟨38251, by decide⟩,⟨38252, by decide⟩,⟨38253, by decide⟩,⟨38254, by decide⟩,⟨38255, by decide⟩,⟨38256, by decide⟩,⟨38257, by decide⟩,⟨38258, by decide⟩]
def part5 : List (Fin 77381) := [⟨38259, by decide⟩,⟨38260, by decide⟩,⟨38261, by decide⟩,⟨38262, by decide⟩,⟨38263, by decide⟩,⟨38264, by decide⟩,⟨38265, by decide⟩,⟨38266, by decide⟩,⟨38267, by decide⟩,⟨38268, by decide⟩,⟨38269, by decide⟩,⟨38270, by decide⟩,⟨38271, by decide⟩,⟨38272, by decide⟩,⟨38273, by decide⟩,⟨38274, by decide⟩]
def part6 : List (Fin 77381) := [⟨38275, by decide⟩,⟨38276, by decide⟩,⟨38277, by decide⟩,⟨38278, by decide⟩,⟨38279, by decide⟩,⟨38280, by decide⟩,⟨38281, by decide⟩,⟨38282, by decide⟩,⟨38283, by decide⟩,⟨38284, by decide⟩,⟨38285, by decide⟩,⟨38286, by decide⟩,⟨38287, by decide⟩,⟨38288, by decide⟩,⟨38289, by decide⟩,⟨38290, by decide⟩]
def part7 : List (Fin 77381) := [⟨38291, by decide⟩,⟨38292, by decide⟩,⟨38293, by decide⟩,⟨38294, by decide⟩,⟨38295, by decide⟩,⟨38296, by decide⟩,⟨38297, by decide⟩,⟨38298, by decide⟩,⟨38299, by decide⟩,⟨38300, by decide⟩,⟨38301, by decide⟩,⟨38302, by decide⟩,⟨38303, by decide⟩,⟨38304, by decide⟩,⟨38305, by decide⟩,⟨38306, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38179 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38179 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38179
