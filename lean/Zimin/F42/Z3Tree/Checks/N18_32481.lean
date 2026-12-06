import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32481`: IDs 32481 … 32608

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32481 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32481
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32481, by decide⟩,⟨32482, by decide⟩,⟨32483, by decide⟩,⟨32484, by decide⟩,⟨32485, by decide⟩,⟨32486, by decide⟩,⟨32487, by decide⟩,⟨32488, by decide⟩,⟨32489, by decide⟩,⟨32490, by decide⟩,⟨32491, by decide⟩,⟨32492, by decide⟩,⟨32493, by decide⟩,⟨32494, by decide⟩,⟨32495, by decide⟩,⟨32496, by decide⟩]
def part1 : List (Fin 77381) := [⟨32497, by decide⟩,⟨32498, by decide⟩,⟨32499, by decide⟩,⟨32500, by decide⟩,⟨32501, by decide⟩,⟨32502, by decide⟩,⟨32503, by decide⟩,⟨32504, by decide⟩,⟨32505, by decide⟩,⟨32506, by decide⟩,⟨32507, by decide⟩,⟨32508, by decide⟩,⟨32509, by decide⟩,⟨32510, by decide⟩,⟨32511, by decide⟩,⟨32512, by decide⟩]
def part2 : List (Fin 77381) := [⟨32513, by decide⟩,⟨32514, by decide⟩,⟨32515, by decide⟩,⟨32516, by decide⟩,⟨32517, by decide⟩,⟨32518, by decide⟩,⟨32519, by decide⟩,⟨32520, by decide⟩,⟨32521, by decide⟩,⟨32522, by decide⟩,⟨32523, by decide⟩,⟨32524, by decide⟩,⟨32525, by decide⟩,⟨32526, by decide⟩,⟨32527, by decide⟩,⟨32528, by decide⟩]
def part3 : List (Fin 77381) := [⟨32529, by decide⟩,⟨32530, by decide⟩,⟨32531, by decide⟩,⟨32532, by decide⟩,⟨32533, by decide⟩,⟨32534, by decide⟩,⟨32535, by decide⟩,⟨32536, by decide⟩,⟨32537, by decide⟩,⟨32538, by decide⟩,⟨32539, by decide⟩,⟨32540, by decide⟩,⟨32541, by decide⟩,⟨32542, by decide⟩,⟨32543, by decide⟩,⟨32544, by decide⟩]
def part4 : List (Fin 77381) := [⟨32545, by decide⟩,⟨32546, by decide⟩,⟨32547, by decide⟩,⟨32548, by decide⟩,⟨32549, by decide⟩,⟨32550, by decide⟩,⟨32551, by decide⟩,⟨32552, by decide⟩,⟨32553, by decide⟩,⟨32554, by decide⟩,⟨32555, by decide⟩,⟨32556, by decide⟩,⟨32557, by decide⟩,⟨32558, by decide⟩,⟨32559, by decide⟩,⟨32560, by decide⟩]
def part5 : List (Fin 77381) := [⟨32561, by decide⟩,⟨32562, by decide⟩,⟨32563, by decide⟩,⟨32564, by decide⟩,⟨32565, by decide⟩,⟨32566, by decide⟩,⟨32567, by decide⟩,⟨32568, by decide⟩,⟨32569, by decide⟩,⟨32570, by decide⟩,⟨32571, by decide⟩,⟨32572, by decide⟩,⟨32573, by decide⟩,⟨32574, by decide⟩,⟨32575, by decide⟩,⟨32576, by decide⟩]
def part6 : List (Fin 77381) := [⟨32577, by decide⟩,⟨32578, by decide⟩,⟨32579, by decide⟩,⟨32580, by decide⟩,⟨32581, by decide⟩,⟨32582, by decide⟩,⟨32583, by decide⟩,⟨32584, by decide⟩,⟨32585, by decide⟩,⟨32586, by decide⟩,⟨32587, by decide⟩,⟨32588, by decide⟩,⟨32589, by decide⟩,⟨32590, by decide⟩,⟨32591, by decide⟩,⟨32592, by decide⟩]
def part7 : List (Fin 77381) := [⟨32593, by decide⟩,⟨32594, by decide⟩,⟨32595, by decide⟩,⟨32596, by decide⟩,⟨32597, by decide⟩,⟨32598, by decide⟩,⟨32599, by decide⟩,⟨32600, by decide⟩,⟨32601, by decide⟩,⟨32602, by decide⟩,⟨32603, by decide⟩,⟨32604, by decide⟩,⟨32605, by decide⟩,⟨32606, by decide⟩,⟨32607, by decide⟩,⟨32608, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32481 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32481 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32481
