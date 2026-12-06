import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_58395`: IDs 58395 … 58522

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 58395 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_58395
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨58395, by decide⟩,⟨58396, by decide⟩,⟨58397, by decide⟩,⟨58398, by decide⟩,⟨58399, by decide⟩,⟨58400, by decide⟩,⟨58401, by decide⟩,⟨58402, by decide⟩,⟨58403, by decide⟩,⟨58404, by decide⟩,⟨58405, by decide⟩,⟨58406, by decide⟩,⟨58407, by decide⟩,⟨58408, by decide⟩,⟨58409, by decide⟩,⟨58410, by decide⟩]
def part1 : List (Fin 77381) := [⟨58411, by decide⟩,⟨58412, by decide⟩,⟨58413, by decide⟩,⟨58414, by decide⟩,⟨58415, by decide⟩,⟨58416, by decide⟩,⟨58417, by decide⟩,⟨58418, by decide⟩,⟨58419, by decide⟩,⟨58420, by decide⟩,⟨58421, by decide⟩,⟨58422, by decide⟩,⟨58423, by decide⟩,⟨58424, by decide⟩,⟨58425, by decide⟩,⟨58426, by decide⟩]
def part2 : List (Fin 77381) := [⟨58427, by decide⟩,⟨58428, by decide⟩,⟨58429, by decide⟩,⟨58430, by decide⟩,⟨58431, by decide⟩,⟨58432, by decide⟩,⟨58433, by decide⟩,⟨58434, by decide⟩,⟨58435, by decide⟩,⟨58436, by decide⟩,⟨58437, by decide⟩,⟨58438, by decide⟩,⟨58439, by decide⟩,⟨58440, by decide⟩,⟨58441, by decide⟩,⟨58442, by decide⟩]
def part3 : List (Fin 77381) := [⟨58443, by decide⟩,⟨58444, by decide⟩,⟨58445, by decide⟩,⟨58446, by decide⟩,⟨58447, by decide⟩,⟨58448, by decide⟩,⟨58449, by decide⟩,⟨58450, by decide⟩,⟨58451, by decide⟩,⟨58452, by decide⟩,⟨58453, by decide⟩,⟨58454, by decide⟩,⟨58455, by decide⟩,⟨58456, by decide⟩,⟨58457, by decide⟩,⟨58458, by decide⟩]
def part4 : List (Fin 77381) := [⟨58459, by decide⟩,⟨58460, by decide⟩,⟨58461, by decide⟩,⟨58462, by decide⟩,⟨58463, by decide⟩,⟨58464, by decide⟩,⟨58465, by decide⟩,⟨58466, by decide⟩,⟨58467, by decide⟩,⟨58468, by decide⟩,⟨58469, by decide⟩,⟨58470, by decide⟩,⟨58471, by decide⟩,⟨58472, by decide⟩,⟨58473, by decide⟩,⟨58474, by decide⟩]
def part5 : List (Fin 77381) := [⟨58475, by decide⟩,⟨58476, by decide⟩,⟨58477, by decide⟩,⟨58478, by decide⟩,⟨58479, by decide⟩,⟨58480, by decide⟩,⟨58481, by decide⟩,⟨58482, by decide⟩,⟨58483, by decide⟩,⟨58484, by decide⟩,⟨58485, by decide⟩,⟨58486, by decide⟩,⟨58487, by decide⟩,⟨58488, by decide⟩,⟨58489, by decide⟩,⟨58490, by decide⟩]
def part6 : List (Fin 77381) := [⟨58491, by decide⟩,⟨58492, by decide⟩,⟨58493, by decide⟩,⟨58494, by decide⟩,⟨58495, by decide⟩,⟨58496, by decide⟩,⟨58497, by decide⟩,⟨58498, by decide⟩,⟨58499, by decide⟩,⟨58500, by decide⟩,⟨58501, by decide⟩,⟨58502, by decide⟩,⟨58503, by decide⟩,⟨58504, by decide⟩,⟨58505, by decide⟩,⟨58506, by decide⟩]
def part7 : List (Fin 77381) := [⟨58507, by decide⟩,⟨58508, by decide⟩,⟨58509, by decide⟩,⟨58510, by decide⟩,⟨58511, by decide⟩,⟨58512, by decide⟩,⟨58513, by decide⟩,⟨58514, by decide⟩,⟨58515, by decide⟩,⟨58516, by decide⟩,⟨58517, by decide⟩,⟨58518, by decide⟩,⟨58519, by decide⟩,⟨58520, by decide⟩,⟨58521, by decide⟩,⟨58522, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 58395 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 58395 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_58395
