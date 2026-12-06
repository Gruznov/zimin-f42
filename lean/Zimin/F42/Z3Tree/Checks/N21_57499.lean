import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57499`: IDs 57499 … 57626

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57499 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57499
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57499, by decide⟩,⟨57500, by decide⟩,⟨57501, by decide⟩,⟨57502, by decide⟩,⟨57503, by decide⟩,⟨57504, by decide⟩,⟨57505, by decide⟩,⟨57506, by decide⟩,⟨57507, by decide⟩,⟨57508, by decide⟩,⟨57509, by decide⟩,⟨57510, by decide⟩,⟨57511, by decide⟩,⟨57512, by decide⟩,⟨57513, by decide⟩,⟨57514, by decide⟩]
def part1 : List (Fin 77381) := [⟨57515, by decide⟩,⟨57516, by decide⟩,⟨57517, by decide⟩,⟨57518, by decide⟩,⟨57519, by decide⟩,⟨57520, by decide⟩,⟨57521, by decide⟩,⟨57522, by decide⟩,⟨57523, by decide⟩,⟨57524, by decide⟩,⟨57525, by decide⟩,⟨57526, by decide⟩,⟨57527, by decide⟩,⟨57528, by decide⟩,⟨57529, by decide⟩,⟨57530, by decide⟩]
def part2 : List (Fin 77381) := [⟨57531, by decide⟩,⟨57532, by decide⟩,⟨57533, by decide⟩,⟨57534, by decide⟩,⟨57535, by decide⟩,⟨57536, by decide⟩,⟨57537, by decide⟩,⟨57538, by decide⟩,⟨57539, by decide⟩,⟨57540, by decide⟩,⟨57541, by decide⟩,⟨57542, by decide⟩,⟨57543, by decide⟩,⟨57544, by decide⟩,⟨57545, by decide⟩,⟨57546, by decide⟩]
def part3 : List (Fin 77381) := [⟨57547, by decide⟩,⟨57548, by decide⟩,⟨57549, by decide⟩,⟨57550, by decide⟩,⟨57551, by decide⟩,⟨57552, by decide⟩,⟨57553, by decide⟩,⟨57554, by decide⟩,⟨57555, by decide⟩,⟨57556, by decide⟩,⟨57557, by decide⟩,⟨57558, by decide⟩,⟨57559, by decide⟩,⟨57560, by decide⟩,⟨57561, by decide⟩,⟨57562, by decide⟩]
def part4 : List (Fin 77381) := [⟨57563, by decide⟩,⟨57564, by decide⟩,⟨57565, by decide⟩,⟨57566, by decide⟩,⟨57567, by decide⟩,⟨57568, by decide⟩,⟨57569, by decide⟩,⟨57570, by decide⟩,⟨57571, by decide⟩,⟨57572, by decide⟩,⟨57573, by decide⟩,⟨57574, by decide⟩,⟨57575, by decide⟩,⟨57576, by decide⟩,⟨57577, by decide⟩,⟨57578, by decide⟩]
def part5 : List (Fin 77381) := [⟨57579, by decide⟩,⟨57580, by decide⟩,⟨57581, by decide⟩,⟨57582, by decide⟩,⟨57583, by decide⟩,⟨57584, by decide⟩,⟨57585, by decide⟩,⟨57586, by decide⟩,⟨57587, by decide⟩,⟨57588, by decide⟩,⟨57589, by decide⟩,⟨57590, by decide⟩,⟨57591, by decide⟩,⟨57592, by decide⟩,⟨57593, by decide⟩,⟨57594, by decide⟩]
def part6 : List (Fin 77381) := [⟨57595, by decide⟩,⟨57596, by decide⟩,⟨57597, by decide⟩,⟨57598, by decide⟩,⟨57599, by decide⟩,⟨57600, by decide⟩,⟨57601, by decide⟩,⟨57602, by decide⟩,⟨57603, by decide⟩,⟨57604, by decide⟩,⟨57605, by decide⟩,⟨57606, by decide⟩,⟨57607, by decide⟩,⟨57608, by decide⟩,⟨57609, by decide⟩,⟨57610, by decide⟩]
def part7 : List (Fin 77381) := [⟨57611, by decide⟩,⟨57612, by decide⟩,⟨57613, by decide⟩,⟨57614, by decide⟩,⟨57615, by decide⟩,⟨57616, by decide⟩,⟨57617, by decide⟩,⟨57618, by decide⟩,⟨57619, by decide⟩,⟨57620, by decide⟩,⟨57621, by decide⟩,⟨57622, by decide⟩,⟨57623, by decide⟩,⟨57624, by decide⟩,⟨57625, by decide⟩,⟨57626, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57499 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57499 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57499
