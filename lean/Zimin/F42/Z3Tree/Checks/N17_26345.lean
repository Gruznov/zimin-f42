import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26345`: IDs 26345 … 26472

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26345 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26345
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26345, by decide⟩,⟨26346, by decide⟩,⟨26347, by decide⟩,⟨26348, by decide⟩,⟨26349, by decide⟩,⟨26350, by decide⟩,⟨26351, by decide⟩,⟨26352, by decide⟩,⟨26353, by decide⟩,⟨26354, by decide⟩,⟨26355, by decide⟩,⟨26356, by decide⟩,⟨26357, by decide⟩,⟨26358, by decide⟩,⟨26359, by decide⟩,⟨26360, by decide⟩]
def part1 : List (Fin 77381) := [⟨26361, by decide⟩,⟨26362, by decide⟩,⟨26363, by decide⟩,⟨26364, by decide⟩,⟨26365, by decide⟩,⟨26366, by decide⟩,⟨26367, by decide⟩,⟨26368, by decide⟩,⟨26369, by decide⟩,⟨26370, by decide⟩,⟨26371, by decide⟩,⟨26372, by decide⟩,⟨26373, by decide⟩,⟨26374, by decide⟩,⟨26375, by decide⟩,⟨26376, by decide⟩]
def part2 : List (Fin 77381) := [⟨26377, by decide⟩,⟨26378, by decide⟩,⟨26379, by decide⟩,⟨26380, by decide⟩,⟨26381, by decide⟩,⟨26382, by decide⟩,⟨26383, by decide⟩,⟨26384, by decide⟩,⟨26385, by decide⟩,⟨26386, by decide⟩,⟨26387, by decide⟩,⟨26388, by decide⟩,⟨26389, by decide⟩,⟨26390, by decide⟩,⟨26391, by decide⟩,⟨26392, by decide⟩]
def part3 : List (Fin 77381) := [⟨26393, by decide⟩,⟨26394, by decide⟩,⟨26395, by decide⟩,⟨26396, by decide⟩,⟨26397, by decide⟩,⟨26398, by decide⟩,⟨26399, by decide⟩,⟨26400, by decide⟩,⟨26401, by decide⟩,⟨26402, by decide⟩,⟨26403, by decide⟩,⟨26404, by decide⟩,⟨26405, by decide⟩,⟨26406, by decide⟩,⟨26407, by decide⟩,⟨26408, by decide⟩]
def part4 : List (Fin 77381) := [⟨26409, by decide⟩,⟨26410, by decide⟩,⟨26411, by decide⟩,⟨26412, by decide⟩,⟨26413, by decide⟩,⟨26414, by decide⟩,⟨26415, by decide⟩,⟨26416, by decide⟩,⟨26417, by decide⟩,⟨26418, by decide⟩,⟨26419, by decide⟩,⟨26420, by decide⟩,⟨26421, by decide⟩,⟨26422, by decide⟩,⟨26423, by decide⟩,⟨26424, by decide⟩]
def part5 : List (Fin 77381) := [⟨26425, by decide⟩,⟨26426, by decide⟩,⟨26427, by decide⟩,⟨26428, by decide⟩,⟨26429, by decide⟩,⟨26430, by decide⟩,⟨26431, by decide⟩,⟨26432, by decide⟩,⟨26433, by decide⟩,⟨26434, by decide⟩,⟨26435, by decide⟩,⟨26436, by decide⟩,⟨26437, by decide⟩,⟨26438, by decide⟩,⟨26439, by decide⟩,⟨26440, by decide⟩]
def part6 : List (Fin 77381) := [⟨26441, by decide⟩,⟨26442, by decide⟩,⟨26443, by decide⟩,⟨26444, by decide⟩,⟨26445, by decide⟩,⟨26446, by decide⟩,⟨26447, by decide⟩,⟨26448, by decide⟩,⟨26449, by decide⟩,⟨26450, by decide⟩,⟨26451, by decide⟩,⟨26452, by decide⟩,⟨26453, by decide⟩,⟨26454, by decide⟩,⟨26455, by decide⟩,⟨26456, by decide⟩]
def part7 : List (Fin 77381) := [⟨26457, by decide⟩,⟨26458, by decide⟩,⟨26459, by decide⟩,⟨26460, by decide⟩,⟨26461, by decide⟩,⟨26462, by decide⟩,⟨26463, by decide⟩,⟨26464, by decide⟩,⟨26465, by decide⟩,⟨26466, by decide⟩,⟨26467, by decide⟩,⟨26468, by decide⟩,⟨26469, by decide⟩,⟨26470, by decide⟩,⟨26471, by decide⟩,⟨26472, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26345 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26345 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26345
