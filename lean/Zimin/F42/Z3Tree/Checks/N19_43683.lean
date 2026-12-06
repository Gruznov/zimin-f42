import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43683`: IDs 43683 … 43810

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43683 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43683
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43683, by decide⟩,⟨43684, by decide⟩,⟨43685, by decide⟩,⟨43686, by decide⟩,⟨43687, by decide⟩,⟨43688, by decide⟩,⟨43689, by decide⟩,⟨43690, by decide⟩,⟨43691, by decide⟩,⟨43692, by decide⟩,⟨43693, by decide⟩,⟨43694, by decide⟩,⟨43695, by decide⟩,⟨43696, by decide⟩,⟨43697, by decide⟩,⟨43698, by decide⟩]
def part1 : List (Fin 77381) := [⟨43699, by decide⟩,⟨43700, by decide⟩,⟨43701, by decide⟩,⟨43702, by decide⟩,⟨43703, by decide⟩,⟨43704, by decide⟩,⟨43705, by decide⟩,⟨43706, by decide⟩,⟨43707, by decide⟩,⟨43708, by decide⟩,⟨43709, by decide⟩,⟨43710, by decide⟩,⟨43711, by decide⟩,⟨43712, by decide⟩,⟨43713, by decide⟩,⟨43714, by decide⟩]
def part2 : List (Fin 77381) := [⟨43715, by decide⟩,⟨43716, by decide⟩,⟨43717, by decide⟩,⟨43718, by decide⟩,⟨43719, by decide⟩,⟨43720, by decide⟩,⟨43721, by decide⟩,⟨43722, by decide⟩,⟨43723, by decide⟩,⟨43724, by decide⟩,⟨43725, by decide⟩,⟨43726, by decide⟩,⟨43727, by decide⟩,⟨43728, by decide⟩,⟨43729, by decide⟩,⟨43730, by decide⟩]
def part3 : List (Fin 77381) := [⟨43731, by decide⟩,⟨43732, by decide⟩,⟨43733, by decide⟩,⟨43734, by decide⟩,⟨43735, by decide⟩,⟨43736, by decide⟩,⟨43737, by decide⟩,⟨43738, by decide⟩,⟨43739, by decide⟩,⟨43740, by decide⟩,⟨43741, by decide⟩,⟨43742, by decide⟩,⟨43743, by decide⟩,⟨43744, by decide⟩,⟨43745, by decide⟩,⟨43746, by decide⟩]
def part4 : List (Fin 77381) := [⟨43747, by decide⟩,⟨43748, by decide⟩,⟨43749, by decide⟩,⟨43750, by decide⟩,⟨43751, by decide⟩,⟨43752, by decide⟩,⟨43753, by decide⟩,⟨43754, by decide⟩,⟨43755, by decide⟩,⟨43756, by decide⟩,⟨43757, by decide⟩,⟨43758, by decide⟩,⟨43759, by decide⟩,⟨43760, by decide⟩,⟨43761, by decide⟩,⟨43762, by decide⟩]
def part5 : List (Fin 77381) := [⟨43763, by decide⟩,⟨43764, by decide⟩,⟨43765, by decide⟩,⟨43766, by decide⟩,⟨43767, by decide⟩,⟨43768, by decide⟩,⟨43769, by decide⟩,⟨43770, by decide⟩,⟨43771, by decide⟩,⟨43772, by decide⟩,⟨43773, by decide⟩,⟨43774, by decide⟩,⟨43775, by decide⟩,⟨43776, by decide⟩,⟨43777, by decide⟩,⟨43778, by decide⟩]
def part6 : List (Fin 77381) := [⟨43779, by decide⟩,⟨43780, by decide⟩,⟨43781, by decide⟩,⟨43782, by decide⟩,⟨43783, by decide⟩,⟨43784, by decide⟩,⟨43785, by decide⟩,⟨43786, by decide⟩,⟨43787, by decide⟩,⟨43788, by decide⟩,⟨43789, by decide⟩,⟨43790, by decide⟩,⟨43791, by decide⟩,⟨43792, by decide⟩,⟨43793, by decide⟩,⟨43794, by decide⟩]
def part7 : List (Fin 77381) := [⟨43795, by decide⟩,⟨43796, by decide⟩,⟨43797, by decide⟩,⟨43798, by decide⟩,⟨43799, by decide⟩,⟨43800, by decide⟩,⟨43801, by decide⟩,⟨43802, by decide⟩,⟨43803, by decide⟩,⟨43804, by decide⟩,⟨43805, by decide⟩,⟨43806, by decide⟩,⟨43807, by decide⟩,⟨43808, by decide⟩,⟨43809, by decide⟩,⟨43810, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43683 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43683 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43683
