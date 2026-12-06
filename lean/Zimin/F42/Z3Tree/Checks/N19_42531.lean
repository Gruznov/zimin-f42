import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42531`: IDs 42531 … 42658

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42531 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42531
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42531, by decide⟩,⟨42532, by decide⟩,⟨42533, by decide⟩,⟨42534, by decide⟩,⟨42535, by decide⟩,⟨42536, by decide⟩,⟨42537, by decide⟩,⟨42538, by decide⟩,⟨42539, by decide⟩,⟨42540, by decide⟩,⟨42541, by decide⟩,⟨42542, by decide⟩,⟨42543, by decide⟩,⟨42544, by decide⟩,⟨42545, by decide⟩,⟨42546, by decide⟩]
def part1 : List (Fin 77381) := [⟨42547, by decide⟩,⟨42548, by decide⟩,⟨42549, by decide⟩,⟨42550, by decide⟩,⟨42551, by decide⟩,⟨42552, by decide⟩,⟨42553, by decide⟩,⟨42554, by decide⟩,⟨42555, by decide⟩,⟨42556, by decide⟩,⟨42557, by decide⟩,⟨42558, by decide⟩,⟨42559, by decide⟩,⟨42560, by decide⟩,⟨42561, by decide⟩,⟨42562, by decide⟩]
def part2 : List (Fin 77381) := [⟨42563, by decide⟩,⟨42564, by decide⟩,⟨42565, by decide⟩,⟨42566, by decide⟩,⟨42567, by decide⟩,⟨42568, by decide⟩,⟨42569, by decide⟩,⟨42570, by decide⟩,⟨42571, by decide⟩,⟨42572, by decide⟩,⟨42573, by decide⟩,⟨42574, by decide⟩,⟨42575, by decide⟩,⟨42576, by decide⟩,⟨42577, by decide⟩,⟨42578, by decide⟩]
def part3 : List (Fin 77381) := [⟨42579, by decide⟩,⟨42580, by decide⟩,⟨42581, by decide⟩,⟨42582, by decide⟩,⟨42583, by decide⟩,⟨42584, by decide⟩,⟨42585, by decide⟩,⟨42586, by decide⟩,⟨42587, by decide⟩,⟨42588, by decide⟩,⟨42589, by decide⟩,⟨42590, by decide⟩,⟨42591, by decide⟩,⟨42592, by decide⟩,⟨42593, by decide⟩,⟨42594, by decide⟩]
def part4 : List (Fin 77381) := [⟨42595, by decide⟩,⟨42596, by decide⟩,⟨42597, by decide⟩,⟨42598, by decide⟩,⟨42599, by decide⟩,⟨42600, by decide⟩,⟨42601, by decide⟩,⟨42602, by decide⟩,⟨42603, by decide⟩,⟨42604, by decide⟩,⟨42605, by decide⟩,⟨42606, by decide⟩,⟨42607, by decide⟩,⟨42608, by decide⟩,⟨42609, by decide⟩,⟨42610, by decide⟩]
def part5 : List (Fin 77381) := [⟨42611, by decide⟩,⟨42612, by decide⟩,⟨42613, by decide⟩,⟨42614, by decide⟩,⟨42615, by decide⟩,⟨42616, by decide⟩,⟨42617, by decide⟩,⟨42618, by decide⟩,⟨42619, by decide⟩,⟨42620, by decide⟩,⟨42621, by decide⟩,⟨42622, by decide⟩,⟨42623, by decide⟩,⟨42624, by decide⟩,⟨42625, by decide⟩,⟨42626, by decide⟩]
def part6 : List (Fin 77381) := [⟨42627, by decide⟩,⟨42628, by decide⟩,⟨42629, by decide⟩,⟨42630, by decide⟩,⟨42631, by decide⟩,⟨42632, by decide⟩,⟨42633, by decide⟩,⟨42634, by decide⟩,⟨42635, by decide⟩,⟨42636, by decide⟩,⟨42637, by decide⟩,⟨42638, by decide⟩,⟨42639, by decide⟩,⟨42640, by decide⟩,⟨42641, by decide⟩,⟨42642, by decide⟩]
def part7 : List (Fin 77381) := [⟨42643, by decide⟩,⟨42644, by decide⟩,⟨42645, by decide⟩,⟨42646, by decide⟩,⟨42647, by decide⟩,⟨42648, by decide⟩,⟨42649, by decide⟩,⟨42650, by decide⟩,⟨42651, by decide⟩,⟨42652, by decide⟩,⟨42653, by decide⟩,⟨42654, by decide⟩,⟨42655, by decide⟩,⟨42656, by decide⟩,⟨42657, by decide⟩,⟨42658, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42531 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42531 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42531
