import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73287`: IDs 73287 … 73414

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73287 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73287
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73287, by decide⟩,⟨73288, by decide⟩,⟨73289, by decide⟩,⟨73290, by decide⟩,⟨73291, by decide⟩,⟨73292, by decide⟩,⟨73293, by decide⟩,⟨73294, by decide⟩,⟨73295, by decide⟩,⟨73296, by decide⟩,⟨73297, by decide⟩,⟨73298, by decide⟩,⟨73299, by decide⟩,⟨73300, by decide⟩,⟨73301, by decide⟩,⟨73302, by decide⟩]
def part1 : List (Fin 77381) := [⟨73303, by decide⟩,⟨73304, by decide⟩,⟨73305, by decide⟩,⟨73306, by decide⟩,⟨73307, by decide⟩,⟨73308, by decide⟩,⟨73309, by decide⟩,⟨73310, by decide⟩,⟨73311, by decide⟩,⟨73312, by decide⟩,⟨73313, by decide⟩,⟨73314, by decide⟩,⟨73315, by decide⟩,⟨73316, by decide⟩,⟨73317, by decide⟩,⟨73318, by decide⟩]
def part2 : List (Fin 77381) := [⟨73319, by decide⟩,⟨73320, by decide⟩,⟨73321, by decide⟩,⟨73322, by decide⟩,⟨73323, by decide⟩,⟨73324, by decide⟩,⟨73325, by decide⟩,⟨73326, by decide⟩,⟨73327, by decide⟩,⟨73328, by decide⟩,⟨73329, by decide⟩,⟨73330, by decide⟩,⟨73331, by decide⟩,⟨73332, by decide⟩,⟨73333, by decide⟩,⟨73334, by decide⟩]
def part3 : List (Fin 77381) := [⟨73335, by decide⟩,⟨73336, by decide⟩,⟨73337, by decide⟩,⟨73338, by decide⟩,⟨73339, by decide⟩,⟨73340, by decide⟩,⟨73341, by decide⟩,⟨73342, by decide⟩,⟨73343, by decide⟩,⟨73344, by decide⟩,⟨73345, by decide⟩,⟨73346, by decide⟩,⟨73347, by decide⟩,⟨73348, by decide⟩,⟨73349, by decide⟩,⟨73350, by decide⟩]
def part4 : List (Fin 77381) := [⟨73351, by decide⟩,⟨73352, by decide⟩,⟨73353, by decide⟩,⟨73354, by decide⟩,⟨73355, by decide⟩,⟨73356, by decide⟩,⟨73357, by decide⟩,⟨73358, by decide⟩,⟨73359, by decide⟩,⟨73360, by decide⟩,⟨73361, by decide⟩,⟨73362, by decide⟩,⟨73363, by decide⟩,⟨73364, by decide⟩,⟨73365, by decide⟩,⟨73366, by decide⟩]
def part5 : List (Fin 77381) := [⟨73367, by decide⟩,⟨73368, by decide⟩,⟨73369, by decide⟩,⟨73370, by decide⟩,⟨73371, by decide⟩,⟨73372, by decide⟩,⟨73373, by decide⟩,⟨73374, by decide⟩,⟨73375, by decide⟩,⟨73376, by decide⟩,⟨73377, by decide⟩,⟨73378, by decide⟩,⟨73379, by decide⟩,⟨73380, by decide⟩,⟨73381, by decide⟩,⟨73382, by decide⟩]
def part6 : List (Fin 77381) := [⟨73383, by decide⟩,⟨73384, by decide⟩,⟨73385, by decide⟩,⟨73386, by decide⟩,⟨73387, by decide⟩,⟨73388, by decide⟩,⟨73389, by decide⟩,⟨73390, by decide⟩,⟨73391, by decide⟩,⟨73392, by decide⟩,⟨73393, by decide⟩,⟨73394, by decide⟩,⟨73395, by decide⟩,⟨73396, by decide⟩,⟨73397, by decide⟩,⟨73398, by decide⟩]
def part7 : List (Fin 77381) := [⟨73399, by decide⟩,⟨73400, by decide⟩,⟨73401, by decide⟩,⟨73402, by decide⟩,⟨73403, by decide⟩,⟨73404, by decide⟩,⟨73405, by decide⟩,⟨73406, by decide⟩,⟨73407, by decide⟩,⟨73408, by decide⟩,⟨73409, by decide⟩,⟨73410, by decide⟩,⟨73411, by decide⟩,⟨73412, by decide⟩,⟨73413, by decide⟩,⟨73414, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73287 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73287 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73287
