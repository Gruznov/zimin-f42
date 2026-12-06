import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43171`: IDs 43171 … 43298

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43171 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43171
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43171, by decide⟩,⟨43172, by decide⟩,⟨43173, by decide⟩,⟨43174, by decide⟩,⟨43175, by decide⟩,⟨43176, by decide⟩,⟨43177, by decide⟩,⟨43178, by decide⟩,⟨43179, by decide⟩,⟨43180, by decide⟩,⟨43181, by decide⟩,⟨43182, by decide⟩,⟨43183, by decide⟩,⟨43184, by decide⟩,⟨43185, by decide⟩,⟨43186, by decide⟩]
def part1 : List (Fin 77381) := [⟨43187, by decide⟩,⟨43188, by decide⟩,⟨43189, by decide⟩,⟨43190, by decide⟩,⟨43191, by decide⟩,⟨43192, by decide⟩,⟨43193, by decide⟩,⟨43194, by decide⟩,⟨43195, by decide⟩,⟨43196, by decide⟩,⟨43197, by decide⟩,⟨43198, by decide⟩,⟨43199, by decide⟩,⟨43200, by decide⟩,⟨43201, by decide⟩,⟨43202, by decide⟩]
def part2 : List (Fin 77381) := [⟨43203, by decide⟩,⟨43204, by decide⟩,⟨43205, by decide⟩,⟨43206, by decide⟩,⟨43207, by decide⟩,⟨43208, by decide⟩,⟨43209, by decide⟩,⟨43210, by decide⟩,⟨43211, by decide⟩,⟨43212, by decide⟩,⟨43213, by decide⟩,⟨43214, by decide⟩,⟨43215, by decide⟩,⟨43216, by decide⟩,⟨43217, by decide⟩,⟨43218, by decide⟩]
def part3 : List (Fin 77381) := [⟨43219, by decide⟩,⟨43220, by decide⟩,⟨43221, by decide⟩,⟨43222, by decide⟩,⟨43223, by decide⟩,⟨43224, by decide⟩,⟨43225, by decide⟩,⟨43226, by decide⟩,⟨43227, by decide⟩,⟨43228, by decide⟩,⟨43229, by decide⟩,⟨43230, by decide⟩,⟨43231, by decide⟩,⟨43232, by decide⟩,⟨43233, by decide⟩,⟨43234, by decide⟩]
def part4 : List (Fin 77381) := [⟨43235, by decide⟩,⟨43236, by decide⟩,⟨43237, by decide⟩,⟨43238, by decide⟩,⟨43239, by decide⟩,⟨43240, by decide⟩,⟨43241, by decide⟩,⟨43242, by decide⟩,⟨43243, by decide⟩,⟨43244, by decide⟩,⟨43245, by decide⟩,⟨43246, by decide⟩,⟨43247, by decide⟩,⟨43248, by decide⟩,⟨43249, by decide⟩,⟨43250, by decide⟩]
def part5 : List (Fin 77381) := [⟨43251, by decide⟩,⟨43252, by decide⟩,⟨43253, by decide⟩,⟨43254, by decide⟩,⟨43255, by decide⟩,⟨43256, by decide⟩,⟨43257, by decide⟩,⟨43258, by decide⟩,⟨43259, by decide⟩,⟨43260, by decide⟩,⟨43261, by decide⟩,⟨43262, by decide⟩,⟨43263, by decide⟩,⟨43264, by decide⟩,⟨43265, by decide⟩,⟨43266, by decide⟩]
def part6 : List (Fin 77381) := [⟨43267, by decide⟩,⟨43268, by decide⟩,⟨43269, by decide⟩,⟨43270, by decide⟩,⟨43271, by decide⟩,⟨43272, by decide⟩,⟨43273, by decide⟩,⟨43274, by decide⟩,⟨43275, by decide⟩,⟨43276, by decide⟩,⟨43277, by decide⟩,⟨43278, by decide⟩,⟨43279, by decide⟩,⟨43280, by decide⟩,⟨43281, by decide⟩,⟨43282, by decide⟩]
def part7 : List (Fin 77381) := [⟨43283, by decide⟩,⟨43284, by decide⟩,⟨43285, by decide⟩,⟨43286, by decide⟩,⟨43287, by decide⟩,⟨43288, by decide⟩,⟨43289, by decide⟩,⟨43290, by decide⟩,⟨43291, by decide⟩,⟨43292, by decide⟩,⟨43293, by decide⟩,⟨43294, by decide⟩,⟨43295, by decide⟩,⟨43296, by decide⟩,⟨43297, by decide⟩,⟨43298, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43171 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43171 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43171
