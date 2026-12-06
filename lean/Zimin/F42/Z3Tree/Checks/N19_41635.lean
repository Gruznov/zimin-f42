import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41635`: IDs 41635 … 41762

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41635 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41635
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41635, by decide⟩,⟨41636, by decide⟩,⟨41637, by decide⟩,⟨41638, by decide⟩,⟨41639, by decide⟩,⟨41640, by decide⟩,⟨41641, by decide⟩,⟨41642, by decide⟩,⟨41643, by decide⟩,⟨41644, by decide⟩,⟨41645, by decide⟩,⟨41646, by decide⟩,⟨41647, by decide⟩,⟨41648, by decide⟩,⟨41649, by decide⟩,⟨41650, by decide⟩]
def part1 : List (Fin 77381) := [⟨41651, by decide⟩,⟨41652, by decide⟩,⟨41653, by decide⟩,⟨41654, by decide⟩,⟨41655, by decide⟩,⟨41656, by decide⟩,⟨41657, by decide⟩,⟨41658, by decide⟩,⟨41659, by decide⟩,⟨41660, by decide⟩,⟨41661, by decide⟩,⟨41662, by decide⟩,⟨41663, by decide⟩,⟨41664, by decide⟩,⟨41665, by decide⟩,⟨41666, by decide⟩]
def part2 : List (Fin 77381) := [⟨41667, by decide⟩,⟨41668, by decide⟩,⟨41669, by decide⟩,⟨41670, by decide⟩,⟨41671, by decide⟩,⟨41672, by decide⟩,⟨41673, by decide⟩,⟨41674, by decide⟩,⟨41675, by decide⟩,⟨41676, by decide⟩,⟨41677, by decide⟩,⟨41678, by decide⟩,⟨41679, by decide⟩,⟨41680, by decide⟩,⟨41681, by decide⟩,⟨41682, by decide⟩]
def part3 : List (Fin 77381) := [⟨41683, by decide⟩,⟨41684, by decide⟩,⟨41685, by decide⟩,⟨41686, by decide⟩,⟨41687, by decide⟩,⟨41688, by decide⟩,⟨41689, by decide⟩,⟨41690, by decide⟩,⟨41691, by decide⟩,⟨41692, by decide⟩,⟨41693, by decide⟩,⟨41694, by decide⟩,⟨41695, by decide⟩,⟨41696, by decide⟩,⟨41697, by decide⟩,⟨41698, by decide⟩]
def part4 : List (Fin 77381) := [⟨41699, by decide⟩,⟨41700, by decide⟩,⟨41701, by decide⟩,⟨41702, by decide⟩,⟨41703, by decide⟩,⟨41704, by decide⟩,⟨41705, by decide⟩,⟨41706, by decide⟩,⟨41707, by decide⟩,⟨41708, by decide⟩,⟨41709, by decide⟩,⟨41710, by decide⟩,⟨41711, by decide⟩,⟨41712, by decide⟩,⟨41713, by decide⟩,⟨41714, by decide⟩]
def part5 : List (Fin 77381) := [⟨41715, by decide⟩,⟨41716, by decide⟩,⟨41717, by decide⟩,⟨41718, by decide⟩,⟨41719, by decide⟩,⟨41720, by decide⟩,⟨41721, by decide⟩,⟨41722, by decide⟩,⟨41723, by decide⟩,⟨41724, by decide⟩,⟨41725, by decide⟩,⟨41726, by decide⟩,⟨41727, by decide⟩,⟨41728, by decide⟩,⟨41729, by decide⟩,⟨41730, by decide⟩]
def part6 : List (Fin 77381) := [⟨41731, by decide⟩,⟨41732, by decide⟩,⟨41733, by decide⟩,⟨41734, by decide⟩,⟨41735, by decide⟩,⟨41736, by decide⟩,⟨41737, by decide⟩,⟨41738, by decide⟩,⟨41739, by decide⟩,⟨41740, by decide⟩,⟨41741, by decide⟩,⟨41742, by decide⟩,⟨41743, by decide⟩,⟨41744, by decide⟩,⟨41745, by decide⟩,⟨41746, by decide⟩]
def part7 : List (Fin 77381) := [⟨41747, by decide⟩,⟨41748, by decide⟩,⟨41749, by decide⟩,⟨41750, by decide⟩,⟨41751, by decide⟩,⟨41752, by decide⟩,⟨41753, by decide⟩,⟨41754, by decide⟩,⟨41755, by decide⟩,⟨41756, by decide⟩,⟨41757, by decide⟩,⟨41758, by decide⟩,⟨41759, by decide⟩,⟨41760, by decide⟩,⟨41761, by decide⟩,⟨41762, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41635 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41635 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41635
