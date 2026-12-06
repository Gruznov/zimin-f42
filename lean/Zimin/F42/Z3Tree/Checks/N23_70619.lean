import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70619`: IDs 70619 … 70746

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70619 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70619
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70619, by decide⟩,⟨70620, by decide⟩,⟨70621, by decide⟩,⟨70622, by decide⟩,⟨70623, by decide⟩,⟨70624, by decide⟩,⟨70625, by decide⟩,⟨70626, by decide⟩,⟨70627, by decide⟩,⟨70628, by decide⟩,⟨70629, by decide⟩,⟨70630, by decide⟩,⟨70631, by decide⟩,⟨70632, by decide⟩,⟨70633, by decide⟩,⟨70634, by decide⟩]
def part1 : List (Fin 77381) := [⟨70635, by decide⟩,⟨70636, by decide⟩,⟨70637, by decide⟩,⟨70638, by decide⟩,⟨70639, by decide⟩,⟨70640, by decide⟩,⟨70641, by decide⟩,⟨70642, by decide⟩,⟨70643, by decide⟩,⟨70644, by decide⟩,⟨70645, by decide⟩,⟨70646, by decide⟩,⟨70647, by decide⟩,⟨70648, by decide⟩,⟨70649, by decide⟩,⟨70650, by decide⟩]
def part2 : List (Fin 77381) := [⟨70651, by decide⟩,⟨70652, by decide⟩,⟨70653, by decide⟩,⟨70654, by decide⟩,⟨70655, by decide⟩,⟨70656, by decide⟩,⟨70657, by decide⟩,⟨70658, by decide⟩,⟨70659, by decide⟩,⟨70660, by decide⟩,⟨70661, by decide⟩,⟨70662, by decide⟩,⟨70663, by decide⟩,⟨70664, by decide⟩,⟨70665, by decide⟩,⟨70666, by decide⟩]
def part3 : List (Fin 77381) := [⟨70667, by decide⟩,⟨70668, by decide⟩,⟨70669, by decide⟩,⟨70670, by decide⟩,⟨70671, by decide⟩,⟨70672, by decide⟩,⟨70673, by decide⟩,⟨70674, by decide⟩,⟨70675, by decide⟩,⟨70676, by decide⟩,⟨70677, by decide⟩,⟨70678, by decide⟩,⟨70679, by decide⟩,⟨70680, by decide⟩,⟨70681, by decide⟩,⟨70682, by decide⟩]
def part4 : List (Fin 77381) := [⟨70683, by decide⟩,⟨70684, by decide⟩,⟨70685, by decide⟩,⟨70686, by decide⟩,⟨70687, by decide⟩,⟨70688, by decide⟩,⟨70689, by decide⟩,⟨70690, by decide⟩,⟨70691, by decide⟩,⟨70692, by decide⟩,⟨70693, by decide⟩,⟨70694, by decide⟩,⟨70695, by decide⟩,⟨70696, by decide⟩,⟨70697, by decide⟩,⟨70698, by decide⟩]
def part5 : List (Fin 77381) := [⟨70699, by decide⟩,⟨70700, by decide⟩,⟨70701, by decide⟩,⟨70702, by decide⟩,⟨70703, by decide⟩,⟨70704, by decide⟩,⟨70705, by decide⟩,⟨70706, by decide⟩,⟨70707, by decide⟩,⟨70708, by decide⟩,⟨70709, by decide⟩,⟨70710, by decide⟩,⟨70711, by decide⟩,⟨70712, by decide⟩,⟨70713, by decide⟩,⟨70714, by decide⟩]
def part6 : List (Fin 77381) := [⟨70715, by decide⟩,⟨70716, by decide⟩,⟨70717, by decide⟩,⟨70718, by decide⟩,⟨70719, by decide⟩,⟨70720, by decide⟩,⟨70721, by decide⟩,⟨70722, by decide⟩,⟨70723, by decide⟩,⟨70724, by decide⟩,⟨70725, by decide⟩,⟨70726, by decide⟩,⟨70727, by decide⟩,⟨70728, by decide⟩,⟨70729, by decide⟩,⟨70730, by decide⟩]
def part7 : List (Fin 77381) := [⟨70731, by decide⟩,⟨70732, by decide⟩,⟨70733, by decide⟩,⟨70734, by decide⟩,⟨70735, by decide⟩,⟨70736, by decide⟩,⟨70737, by decide⟩,⟨70738, by decide⟩,⟨70739, by decide⟩,⟨70740, by decide⟩,⟨70741, by decide⟩,⟨70742, by decide⟩,⟨70743, by decide⟩,⟨70744, by decide⟩,⟨70745, by decide⟩,⟨70746, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70619 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70619 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70619
