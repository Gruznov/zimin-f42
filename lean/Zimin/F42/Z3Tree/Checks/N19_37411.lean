import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_37411`: IDs 37411 … 37538

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37411 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_37411
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37411, by decide⟩,⟨37412, by decide⟩,⟨37413, by decide⟩,⟨37414, by decide⟩,⟨37415, by decide⟩,⟨37416, by decide⟩,⟨37417, by decide⟩,⟨37418, by decide⟩,⟨37419, by decide⟩,⟨37420, by decide⟩,⟨37421, by decide⟩,⟨37422, by decide⟩,⟨37423, by decide⟩,⟨37424, by decide⟩,⟨37425, by decide⟩,⟨37426, by decide⟩]
def part1 : List (Fin 77381) := [⟨37427, by decide⟩,⟨37428, by decide⟩,⟨37429, by decide⟩,⟨37430, by decide⟩,⟨37431, by decide⟩,⟨37432, by decide⟩,⟨37433, by decide⟩,⟨37434, by decide⟩,⟨37435, by decide⟩,⟨37436, by decide⟩,⟨37437, by decide⟩,⟨37438, by decide⟩,⟨37439, by decide⟩,⟨37440, by decide⟩,⟨37441, by decide⟩,⟨37442, by decide⟩]
def part2 : List (Fin 77381) := [⟨37443, by decide⟩,⟨37444, by decide⟩,⟨37445, by decide⟩,⟨37446, by decide⟩,⟨37447, by decide⟩,⟨37448, by decide⟩,⟨37449, by decide⟩,⟨37450, by decide⟩,⟨37451, by decide⟩,⟨37452, by decide⟩,⟨37453, by decide⟩,⟨37454, by decide⟩,⟨37455, by decide⟩,⟨37456, by decide⟩,⟨37457, by decide⟩,⟨37458, by decide⟩]
def part3 : List (Fin 77381) := [⟨37459, by decide⟩,⟨37460, by decide⟩,⟨37461, by decide⟩,⟨37462, by decide⟩,⟨37463, by decide⟩,⟨37464, by decide⟩,⟨37465, by decide⟩,⟨37466, by decide⟩,⟨37467, by decide⟩,⟨37468, by decide⟩,⟨37469, by decide⟩,⟨37470, by decide⟩,⟨37471, by decide⟩,⟨37472, by decide⟩,⟨37473, by decide⟩,⟨37474, by decide⟩]
def part4 : List (Fin 77381) := [⟨37475, by decide⟩,⟨37476, by decide⟩,⟨37477, by decide⟩,⟨37478, by decide⟩,⟨37479, by decide⟩,⟨37480, by decide⟩,⟨37481, by decide⟩,⟨37482, by decide⟩,⟨37483, by decide⟩,⟨37484, by decide⟩,⟨37485, by decide⟩,⟨37486, by decide⟩,⟨37487, by decide⟩,⟨37488, by decide⟩,⟨37489, by decide⟩,⟨37490, by decide⟩]
def part5 : List (Fin 77381) := [⟨37491, by decide⟩,⟨37492, by decide⟩,⟨37493, by decide⟩,⟨37494, by decide⟩,⟨37495, by decide⟩,⟨37496, by decide⟩,⟨37497, by decide⟩,⟨37498, by decide⟩,⟨37499, by decide⟩,⟨37500, by decide⟩,⟨37501, by decide⟩,⟨37502, by decide⟩,⟨37503, by decide⟩,⟨37504, by decide⟩,⟨37505, by decide⟩,⟨37506, by decide⟩]
def part6 : List (Fin 77381) := [⟨37507, by decide⟩,⟨37508, by decide⟩,⟨37509, by decide⟩,⟨37510, by decide⟩,⟨37511, by decide⟩,⟨37512, by decide⟩,⟨37513, by decide⟩,⟨37514, by decide⟩,⟨37515, by decide⟩,⟨37516, by decide⟩,⟨37517, by decide⟩,⟨37518, by decide⟩,⟨37519, by decide⟩,⟨37520, by decide⟩,⟨37521, by decide⟩,⟨37522, by decide⟩]
def part7 : List (Fin 77381) := [⟨37523, by decide⟩,⟨37524, by decide⟩,⟨37525, by decide⟩,⟨37526, by decide⟩,⟨37527, by decide⟩,⟨37528, by decide⟩,⟨37529, by decide⟩,⟨37530, by decide⟩,⟨37531, by decide⟩,⟨37532, by decide⟩,⟨37533, by decide⟩,⟨37534, by decide⟩,⟨37535, by decide⟩,⟨37536, by decide⟩,⟨37537, by decide⟩,⟨37538, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37411 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37411 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_37411
