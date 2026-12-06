import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_54611`: IDs 54611 … 54738

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54611 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_54611
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54611, by decide⟩,⟨54612, by decide⟩,⟨54613, by decide⟩,⟨54614, by decide⟩,⟨54615, by decide⟩,⟨54616, by decide⟩,⟨54617, by decide⟩,⟨54618, by decide⟩,⟨54619, by decide⟩,⟨54620, by decide⟩,⟨54621, by decide⟩,⟨54622, by decide⟩,⟨54623, by decide⟩,⟨54624, by decide⟩,⟨54625, by decide⟩,⟨54626, by decide⟩]
def part1 : List (Fin 77381) := [⟨54627, by decide⟩,⟨54628, by decide⟩,⟨54629, by decide⟩,⟨54630, by decide⟩,⟨54631, by decide⟩,⟨54632, by decide⟩,⟨54633, by decide⟩,⟨54634, by decide⟩,⟨54635, by decide⟩,⟨54636, by decide⟩,⟨54637, by decide⟩,⟨54638, by decide⟩,⟨54639, by decide⟩,⟨54640, by decide⟩,⟨54641, by decide⟩,⟨54642, by decide⟩]
def part2 : List (Fin 77381) := [⟨54643, by decide⟩,⟨54644, by decide⟩,⟨54645, by decide⟩,⟨54646, by decide⟩,⟨54647, by decide⟩,⟨54648, by decide⟩,⟨54649, by decide⟩,⟨54650, by decide⟩,⟨54651, by decide⟩,⟨54652, by decide⟩,⟨54653, by decide⟩,⟨54654, by decide⟩,⟨54655, by decide⟩,⟨54656, by decide⟩,⟨54657, by decide⟩,⟨54658, by decide⟩]
def part3 : List (Fin 77381) := [⟨54659, by decide⟩,⟨54660, by decide⟩,⟨54661, by decide⟩,⟨54662, by decide⟩,⟨54663, by decide⟩,⟨54664, by decide⟩,⟨54665, by decide⟩,⟨54666, by decide⟩,⟨54667, by decide⟩,⟨54668, by decide⟩,⟨54669, by decide⟩,⟨54670, by decide⟩,⟨54671, by decide⟩,⟨54672, by decide⟩,⟨54673, by decide⟩,⟨54674, by decide⟩]
def part4 : List (Fin 77381) := [⟨54675, by decide⟩,⟨54676, by decide⟩,⟨54677, by decide⟩,⟨54678, by decide⟩,⟨54679, by decide⟩,⟨54680, by decide⟩,⟨54681, by decide⟩,⟨54682, by decide⟩,⟨54683, by decide⟩,⟨54684, by decide⟩,⟨54685, by decide⟩,⟨54686, by decide⟩,⟨54687, by decide⟩,⟨54688, by decide⟩,⟨54689, by decide⟩,⟨54690, by decide⟩]
def part5 : List (Fin 77381) := [⟨54691, by decide⟩,⟨54692, by decide⟩,⟨54693, by decide⟩,⟨54694, by decide⟩,⟨54695, by decide⟩,⟨54696, by decide⟩,⟨54697, by decide⟩,⟨54698, by decide⟩,⟨54699, by decide⟩,⟨54700, by decide⟩,⟨54701, by decide⟩,⟨54702, by decide⟩,⟨54703, by decide⟩,⟨54704, by decide⟩,⟨54705, by decide⟩,⟨54706, by decide⟩]
def part6 : List (Fin 77381) := [⟨54707, by decide⟩,⟨54708, by decide⟩,⟨54709, by decide⟩,⟨54710, by decide⟩,⟨54711, by decide⟩,⟨54712, by decide⟩,⟨54713, by decide⟩,⟨54714, by decide⟩,⟨54715, by decide⟩,⟨54716, by decide⟩,⟨54717, by decide⟩,⟨54718, by decide⟩,⟨54719, by decide⟩,⟨54720, by decide⟩,⟨54721, by decide⟩,⟨54722, by decide⟩]
def part7 : List (Fin 77381) := [⟨54723, by decide⟩,⟨54724, by decide⟩,⟨54725, by decide⟩,⟨54726, by decide⟩,⟨54727, by decide⟩,⟨54728, by decide⟩,⟨54729, by decide⟩,⟨54730, by decide⟩,⟨54731, by decide⟩,⟨54732, by decide⟩,⟨54733, by decide⟩,⟨54734, by decide⟩,⟨54735, by decide⟩,⟨54736, by decide⟩,⟨54737, by decide⟩,⟨54738, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54611 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54611 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_54611
