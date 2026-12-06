import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22505`: IDs 22505 … 22632

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22505 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22505
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22505, by decide⟩,⟨22506, by decide⟩,⟨22507, by decide⟩,⟨22508, by decide⟩,⟨22509, by decide⟩,⟨22510, by decide⟩,⟨22511, by decide⟩,⟨22512, by decide⟩,⟨22513, by decide⟩,⟨22514, by decide⟩,⟨22515, by decide⟩,⟨22516, by decide⟩,⟨22517, by decide⟩,⟨22518, by decide⟩,⟨22519, by decide⟩,⟨22520, by decide⟩]
def part1 : List (Fin 77381) := [⟨22521, by decide⟩,⟨22522, by decide⟩,⟨22523, by decide⟩,⟨22524, by decide⟩,⟨22525, by decide⟩,⟨22526, by decide⟩,⟨22527, by decide⟩,⟨22528, by decide⟩,⟨22529, by decide⟩,⟨22530, by decide⟩,⟨22531, by decide⟩,⟨22532, by decide⟩,⟨22533, by decide⟩,⟨22534, by decide⟩,⟨22535, by decide⟩,⟨22536, by decide⟩]
def part2 : List (Fin 77381) := [⟨22537, by decide⟩,⟨22538, by decide⟩,⟨22539, by decide⟩,⟨22540, by decide⟩,⟨22541, by decide⟩,⟨22542, by decide⟩,⟨22543, by decide⟩,⟨22544, by decide⟩,⟨22545, by decide⟩,⟨22546, by decide⟩,⟨22547, by decide⟩,⟨22548, by decide⟩,⟨22549, by decide⟩,⟨22550, by decide⟩,⟨22551, by decide⟩,⟨22552, by decide⟩]
def part3 : List (Fin 77381) := [⟨22553, by decide⟩,⟨22554, by decide⟩,⟨22555, by decide⟩,⟨22556, by decide⟩,⟨22557, by decide⟩,⟨22558, by decide⟩,⟨22559, by decide⟩,⟨22560, by decide⟩,⟨22561, by decide⟩,⟨22562, by decide⟩,⟨22563, by decide⟩,⟨22564, by decide⟩,⟨22565, by decide⟩,⟨22566, by decide⟩,⟨22567, by decide⟩,⟨22568, by decide⟩]
def part4 : List (Fin 77381) := [⟨22569, by decide⟩,⟨22570, by decide⟩,⟨22571, by decide⟩,⟨22572, by decide⟩,⟨22573, by decide⟩,⟨22574, by decide⟩,⟨22575, by decide⟩,⟨22576, by decide⟩,⟨22577, by decide⟩,⟨22578, by decide⟩,⟨22579, by decide⟩,⟨22580, by decide⟩,⟨22581, by decide⟩,⟨22582, by decide⟩,⟨22583, by decide⟩,⟨22584, by decide⟩]
def part5 : List (Fin 77381) := [⟨22585, by decide⟩,⟨22586, by decide⟩,⟨22587, by decide⟩,⟨22588, by decide⟩,⟨22589, by decide⟩,⟨22590, by decide⟩,⟨22591, by decide⟩,⟨22592, by decide⟩,⟨22593, by decide⟩,⟨22594, by decide⟩,⟨22595, by decide⟩,⟨22596, by decide⟩,⟨22597, by decide⟩,⟨22598, by decide⟩,⟨22599, by decide⟩,⟨22600, by decide⟩]
def part6 : List (Fin 77381) := [⟨22601, by decide⟩,⟨22602, by decide⟩,⟨22603, by decide⟩,⟨22604, by decide⟩,⟨22605, by decide⟩,⟨22606, by decide⟩,⟨22607, by decide⟩,⟨22608, by decide⟩,⟨22609, by decide⟩,⟨22610, by decide⟩,⟨22611, by decide⟩,⟨22612, by decide⟩,⟨22613, by decide⟩,⟨22614, by decide⟩,⟨22615, by decide⟩,⟨22616, by decide⟩]
def part7 : List (Fin 77381) := [⟨22617, by decide⟩,⟨22618, by decide⟩,⟨22619, by decide⟩,⟨22620, by decide⟩,⟨22621, by decide⟩,⟨22622, by decide⟩,⟨22623, by decide⟩,⟨22624, by decide⟩,⟨22625, by decide⟩,⟨22626, by decide⟩,⟨22627, by decide⟩,⟨22628, by decide⟩,⟨22629, by decide⟩,⟨22630, by decide⟩,⟨22631, by decide⟩,⟨22632, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22505 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22505 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22505
