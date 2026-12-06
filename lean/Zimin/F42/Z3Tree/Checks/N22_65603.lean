import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65603`: IDs 65603 … 65730

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65603 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65603
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65603, by decide⟩,⟨65604, by decide⟩,⟨65605, by decide⟩,⟨65606, by decide⟩,⟨65607, by decide⟩,⟨65608, by decide⟩,⟨65609, by decide⟩,⟨65610, by decide⟩,⟨65611, by decide⟩,⟨65612, by decide⟩,⟨65613, by decide⟩,⟨65614, by decide⟩,⟨65615, by decide⟩,⟨65616, by decide⟩,⟨65617, by decide⟩,⟨65618, by decide⟩]
def part1 : List (Fin 77381) := [⟨65619, by decide⟩,⟨65620, by decide⟩,⟨65621, by decide⟩,⟨65622, by decide⟩,⟨65623, by decide⟩,⟨65624, by decide⟩,⟨65625, by decide⟩,⟨65626, by decide⟩,⟨65627, by decide⟩,⟨65628, by decide⟩,⟨65629, by decide⟩,⟨65630, by decide⟩,⟨65631, by decide⟩,⟨65632, by decide⟩,⟨65633, by decide⟩,⟨65634, by decide⟩]
def part2 : List (Fin 77381) := [⟨65635, by decide⟩,⟨65636, by decide⟩,⟨65637, by decide⟩,⟨65638, by decide⟩,⟨65639, by decide⟩,⟨65640, by decide⟩,⟨65641, by decide⟩,⟨65642, by decide⟩,⟨65643, by decide⟩,⟨65644, by decide⟩,⟨65645, by decide⟩,⟨65646, by decide⟩,⟨65647, by decide⟩,⟨65648, by decide⟩,⟨65649, by decide⟩,⟨65650, by decide⟩]
def part3 : List (Fin 77381) := [⟨65651, by decide⟩,⟨65652, by decide⟩,⟨65653, by decide⟩,⟨65654, by decide⟩,⟨65655, by decide⟩,⟨65656, by decide⟩,⟨65657, by decide⟩,⟨65658, by decide⟩,⟨65659, by decide⟩,⟨65660, by decide⟩,⟨65661, by decide⟩,⟨65662, by decide⟩,⟨65663, by decide⟩,⟨65664, by decide⟩,⟨65665, by decide⟩,⟨65666, by decide⟩]
def part4 : List (Fin 77381) := [⟨65667, by decide⟩,⟨65668, by decide⟩,⟨65669, by decide⟩,⟨65670, by decide⟩,⟨65671, by decide⟩,⟨65672, by decide⟩,⟨65673, by decide⟩,⟨65674, by decide⟩,⟨65675, by decide⟩,⟨65676, by decide⟩,⟨65677, by decide⟩,⟨65678, by decide⟩,⟨65679, by decide⟩,⟨65680, by decide⟩,⟨65681, by decide⟩,⟨65682, by decide⟩]
def part5 : List (Fin 77381) := [⟨65683, by decide⟩,⟨65684, by decide⟩,⟨65685, by decide⟩,⟨65686, by decide⟩,⟨65687, by decide⟩,⟨65688, by decide⟩,⟨65689, by decide⟩,⟨65690, by decide⟩,⟨65691, by decide⟩,⟨65692, by decide⟩,⟨65693, by decide⟩,⟨65694, by decide⟩,⟨65695, by decide⟩,⟨65696, by decide⟩,⟨65697, by decide⟩,⟨65698, by decide⟩]
def part6 : List (Fin 77381) := [⟨65699, by decide⟩,⟨65700, by decide⟩,⟨65701, by decide⟩,⟨65702, by decide⟩,⟨65703, by decide⟩,⟨65704, by decide⟩,⟨65705, by decide⟩,⟨65706, by decide⟩,⟨65707, by decide⟩,⟨65708, by decide⟩,⟨65709, by decide⟩,⟨65710, by decide⟩,⟨65711, by decide⟩,⟨65712, by decide⟩,⟨65713, by decide⟩,⟨65714, by decide⟩]
def part7 : List (Fin 77381) := [⟨65715, by decide⟩,⟨65716, by decide⟩,⟨65717, by decide⟩,⟨65718, by decide⟩,⟨65719, by decide⟩,⟨65720, by decide⟩,⟨65721, by decide⟩,⟨65722, by decide⟩,⟨65723, by decide⟩,⟨65724, by decide⟩,⟨65725, by decide⟩,⟨65726, by decide⟩,⟨65727, by decide⟩,⟨65728, by decide⟩,⟨65729, by decide⟩,⟨65730, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65603 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65603 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65603
