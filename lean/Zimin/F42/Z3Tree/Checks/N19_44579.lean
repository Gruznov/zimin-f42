import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44579`: IDs 44579 … 44706

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44579 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44579
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44579, by decide⟩,⟨44580, by decide⟩,⟨44581, by decide⟩,⟨44582, by decide⟩,⟨44583, by decide⟩,⟨44584, by decide⟩,⟨44585, by decide⟩,⟨44586, by decide⟩,⟨44587, by decide⟩,⟨44588, by decide⟩,⟨44589, by decide⟩,⟨44590, by decide⟩,⟨44591, by decide⟩,⟨44592, by decide⟩,⟨44593, by decide⟩,⟨44594, by decide⟩]
def part1 : List (Fin 77381) := [⟨44595, by decide⟩,⟨44596, by decide⟩,⟨44597, by decide⟩,⟨44598, by decide⟩,⟨44599, by decide⟩,⟨44600, by decide⟩,⟨44601, by decide⟩,⟨44602, by decide⟩,⟨44603, by decide⟩,⟨44604, by decide⟩,⟨44605, by decide⟩,⟨44606, by decide⟩,⟨44607, by decide⟩,⟨44608, by decide⟩,⟨44609, by decide⟩,⟨44610, by decide⟩]
def part2 : List (Fin 77381) := [⟨44611, by decide⟩,⟨44612, by decide⟩,⟨44613, by decide⟩,⟨44614, by decide⟩,⟨44615, by decide⟩,⟨44616, by decide⟩,⟨44617, by decide⟩,⟨44618, by decide⟩,⟨44619, by decide⟩,⟨44620, by decide⟩,⟨44621, by decide⟩,⟨44622, by decide⟩,⟨44623, by decide⟩,⟨44624, by decide⟩,⟨44625, by decide⟩,⟨44626, by decide⟩]
def part3 : List (Fin 77381) := [⟨44627, by decide⟩,⟨44628, by decide⟩,⟨44629, by decide⟩,⟨44630, by decide⟩,⟨44631, by decide⟩,⟨44632, by decide⟩,⟨44633, by decide⟩,⟨44634, by decide⟩,⟨44635, by decide⟩,⟨44636, by decide⟩,⟨44637, by decide⟩,⟨44638, by decide⟩,⟨44639, by decide⟩,⟨44640, by decide⟩,⟨44641, by decide⟩,⟨44642, by decide⟩]
def part4 : List (Fin 77381) := [⟨44643, by decide⟩,⟨44644, by decide⟩,⟨44645, by decide⟩,⟨44646, by decide⟩,⟨44647, by decide⟩,⟨44648, by decide⟩,⟨44649, by decide⟩,⟨44650, by decide⟩,⟨44651, by decide⟩,⟨44652, by decide⟩,⟨44653, by decide⟩,⟨44654, by decide⟩,⟨44655, by decide⟩,⟨44656, by decide⟩,⟨44657, by decide⟩,⟨44658, by decide⟩]
def part5 : List (Fin 77381) := [⟨44659, by decide⟩,⟨44660, by decide⟩,⟨44661, by decide⟩,⟨44662, by decide⟩,⟨44663, by decide⟩,⟨44664, by decide⟩,⟨44665, by decide⟩,⟨44666, by decide⟩,⟨44667, by decide⟩,⟨44668, by decide⟩,⟨44669, by decide⟩,⟨44670, by decide⟩,⟨44671, by decide⟩,⟨44672, by decide⟩,⟨44673, by decide⟩,⟨44674, by decide⟩]
def part6 : List (Fin 77381) := [⟨44675, by decide⟩,⟨44676, by decide⟩,⟨44677, by decide⟩,⟨44678, by decide⟩,⟨44679, by decide⟩,⟨44680, by decide⟩,⟨44681, by decide⟩,⟨44682, by decide⟩,⟨44683, by decide⟩,⟨44684, by decide⟩,⟨44685, by decide⟩,⟨44686, by decide⟩,⟨44687, by decide⟩,⟨44688, by decide⟩,⟨44689, by decide⟩,⟨44690, by decide⟩]
def part7 : List (Fin 77381) := [⟨44691, by decide⟩,⟨44692, by decide⟩,⟨44693, by decide⟩,⟨44694, by decide⟩,⟨44695, by decide⟩,⟨44696, by decide⟩,⟨44697, by decide⟩,⟨44698, by decide⟩,⟨44699, by decide⟩,⟨44700, by decide⟩,⟨44701, by decide⟩,⟨44702, by decide⟩,⟨44703, by decide⟩,⟨44704, by decide⟩,⟨44705, by decide⟩,⟨44706, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44579 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44579 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44579
