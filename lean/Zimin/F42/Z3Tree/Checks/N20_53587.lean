import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53587`: IDs 53587 … 53714

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53587 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53587
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53587, by decide⟩,⟨53588, by decide⟩,⟨53589, by decide⟩,⟨53590, by decide⟩,⟨53591, by decide⟩,⟨53592, by decide⟩,⟨53593, by decide⟩,⟨53594, by decide⟩,⟨53595, by decide⟩,⟨53596, by decide⟩,⟨53597, by decide⟩,⟨53598, by decide⟩,⟨53599, by decide⟩,⟨53600, by decide⟩,⟨53601, by decide⟩,⟨53602, by decide⟩]
def part1 : List (Fin 77381) := [⟨53603, by decide⟩,⟨53604, by decide⟩,⟨53605, by decide⟩,⟨53606, by decide⟩,⟨53607, by decide⟩,⟨53608, by decide⟩,⟨53609, by decide⟩,⟨53610, by decide⟩,⟨53611, by decide⟩,⟨53612, by decide⟩,⟨53613, by decide⟩,⟨53614, by decide⟩,⟨53615, by decide⟩,⟨53616, by decide⟩,⟨53617, by decide⟩,⟨53618, by decide⟩]
def part2 : List (Fin 77381) := [⟨53619, by decide⟩,⟨53620, by decide⟩,⟨53621, by decide⟩,⟨53622, by decide⟩,⟨53623, by decide⟩,⟨53624, by decide⟩,⟨53625, by decide⟩,⟨53626, by decide⟩,⟨53627, by decide⟩,⟨53628, by decide⟩,⟨53629, by decide⟩,⟨53630, by decide⟩,⟨53631, by decide⟩,⟨53632, by decide⟩,⟨53633, by decide⟩,⟨53634, by decide⟩]
def part3 : List (Fin 77381) := [⟨53635, by decide⟩,⟨53636, by decide⟩,⟨53637, by decide⟩,⟨53638, by decide⟩,⟨53639, by decide⟩,⟨53640, by decide⟩,⟨53641, by decide⟩,⟨53642, by decide⟩,⟨53643, by decide⟩,⟨53644, by decide⟩,⟨53645, by decide⟩,⟨53646, by decide⟩,⟨53647, by decide⟩,⟨53648, by decide⟩,⟨53649, by decide⟩,⟨53650, by decide⟩]
def part4 : List (Fin 77381) := [⟨53651, by decide⟩,⟨53652, by decide⟩,⟨53653, by decide⟩,⟨53654, by decide⟩,⟨53655, by decide⟩,⟨53656, by decide⟩,⟨53657, by decide⟩,⟨53658, by decide⟩,⟨53659, by decide⟩,⟨53660, by decide⟩,⟨53661, by decide⟩,⟨53662, by decide⟩,⟨53663, by decide⟩,⟨53664, by decide⟩,⟨53665, by decide⟩,⟨53666, by decide⟩]
def part5 : List (Fin 77381) := [⟨53667, by decide⟩,⟨53668, by decide⟩,⟨53669, by decide⟩,⟨53670, by decide⟩,⟨53671, by decide⟩,⟨53672, by decide⟩,⟨53673, by decide⟩,⟨53674, by decide⟩,⟨53675, by decide⟩,⟨53676, by decide⟩,⟨53677, by decide⟩,⟨53678, by decide⟩,⟨53679, by decide⟩,⟨53680, by decide⟩,⟨53681, by decide⟩,⟨53682, by decide⟩]
def part6 : List (Fin 77381) := [⟨53683, by decide⟩,⟨53684, by decide⟩,⟨53685, by decide⟩,⟨53686, by decide⟩,⟨53687, by decide⟩,⟨53688, by decide⟩,⟨53689, by decide⟩,⟨53690, by decide⟩,⟨53691, by decide⟩,⟨53692, by decide⟩,⟨53693, by decide⟩,⟨53694, by decide⟩,⟨53695, by decide⟩,⟨53696, by decide⟩,⟨53697, by decide⟩,⟨53698, by decide⟩]
def part7 : List (Fin 77381) := [⟨53699, by decide⟩,⟨53700, by decide⟩,⟨53701, by decide⟩,⟨53702, by decide⟩,⟨53703, by decide⟩,⟨53704, by decide⟩,⟨53705, by decide⟩,⟨53706, by decide⟩,⟨53707, by decide⟩,⟨53708, by decide⟩,⟨53709, by decide⟩,⟨53710, by decide⟩,⟨53711, by decide⟩,⟨53712, by decide⟩,⟨53713, by decide⟩,⟨53714, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53587 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53587 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53587
