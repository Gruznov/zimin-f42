import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35681`: IDs 35681 … 35808

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35681 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35681
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35681, by decide⟩,⟨35682, by decide⟩,⟨35683, by decide⟩,⟨35684, by decide⟩,⟨35685, by decide⟩,⟨35686, by decide⟩,⟨35687, by decide⟩,⟨35688, by decide⟩,⟨35689, by decide⟩,⟨35690, by decide⟩,⟨35691, by decide⟩,⟨35692, by decide⟩,⟨35693, by decide⟩,⟨35694, by decide⟩,⟨35695, by decide⟩,⟨35696, by decide⟩]
def part1 : List (Fin 77381) := [⟨35697, by decide⟩,⟨35698, by decide⟩,⟨35699, by decide⟩,⟨35700, by decide⟩,⟨35701, by decide⟩,⟨35702, by decide⟩,⟨35703, by decide⟩,⟨35704, by decide⟩,⟨35705, by decide⟩,⟨35706, by decide⟩,⟨35707, by decide⟩,⟨35708, by decide⟩,⟨35709, by decide⟩,⟨35710, by decide⟩,⟨35711, by decide⟩,⟨35712, by decide⟩]
def part2 : List (Fin 77381) := [⟨35713, by decide⟩,⟨35714, by decide⟩,⟨35715, by decide⟩,⟨35716, by decide⟩,⟨35717, by decide⟩,⟨35718, by decide⟩,⟨35719, by decide⟩,⟨35720, by decide⟩,⟨35721, by decide⟩,⟨35722, by decide⟩,⟨35723, by decide⟩,⟨35724, by decide⟩,⟨35725, by decide⟩,⟨35726, by decide⟩,⟨35727, by decide⟩,⟨35728, by decide⟩]
def part3 : List (Fin 77381) := [⟨35729, by decide⟩,⟨35730, by decide⟩,⟨35731, by decide⟩,⟨35732, by decide⟩,⟨35733, by decide⟩,⟨35734, by decide⟩,⟨35735, by decide⟩,⟨35736, by decide⟩,⟨35737, by decide⟩,⟨35738, by decide⟩,⟨35739, by decide⟩,⟨35740, by decide⟩,⟨35741, by decide⟩,⟨35742, by decide⟩,⟨35743, by decide⟩,⟨35744, by decide⟩]
def part4 : List (Fin 77381) := [⟨35745, by decide⟩,⟨35746, by decide⟩,⟨35747, by decide⟩,⟨35748, by decide⟩,⟨35749, by decide⟩,⟨35750, by decide⟩,⟨35751, by decide⟩,⟨35752, by decide⟩,⟨35753, by decide⟩,⟨35754, by decide⟩,⟨35755, by decide⟩,⟨35756, by decide⟩,⟨35757, by decide⟩,⟨35758, by decide⟩,⟨35759, by decide⟩,⟨35760, by decide⟩]
def part5 : List (Fin 77381) := [⟨35761, by decide⟩,⟨35762, by decide⟩,⟨35763, by decide⟩,⟨35764, by decide⟩,⟨35765, by decide⟩,⟨35766, by decide⟩,⟨35767, by decide⟩,⟨35768, by decide⟩,⟨35769, by decide⟩,⟨35770, by decide⟩,⟨35771, by decide⟩,⟨35772, by decide⟩,⟨35773, by decide⟩,⟨35774, by decide⟩,⟨35775, by decide⟩,⟨35776, by decide⟩]
def part6 : List (Fin 77381) := [⟨35777, by decide⟩,⟨35778, by decide⟩,⟨35779, by decide⟩,⟨35780, by decide⟩,⟨35781, by decide⟩,⟨35782, by decide⟩,⟨35783, by decide⟩,⟨35784, by decide⟩,⟨35785, by decide⟩,⟨35786, by decide⟩,⟨35787, by decide⟩,⟨35788, by decide⟩,⟨35789, by decide⟩,⟨35790, by decide⟩,⟨35791, by decide⟩,⟨35792, by decide⟩]
def part7 : List (Fin 77381) := [⟨35793, by decide⟩,⟨35794, by decide⟩,⟨35795, by decide⟩,⟨35796, by decide⟩,⟨35797, by decide⟩,⟨35798, by decide⟩,⟨35799, by decide⟩,⟨35800, by decide⟩,⟨35801, by decide⟩,⟨35802, by decide⟩,⟨35803, by decide⟩,⟨35804, by decide⟩,⟨35805, by decide⟩,⟨35806, by decide⟩,⟨35807, by decide⟩,⟨35808, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35681 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35681 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35681
