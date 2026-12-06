import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33633`: IDs 33633 … 33760

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33633 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33633
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33633, by decide⟩,⟨33634, by decide⟩,⟨33635, by decide⟩,⟨33636, by decide⟩,⟨33637, by decide⟩,⟨33638, by decide⟩,⟨33639, by decide⟩,⟨33640, by decide⟩,⟨33641, by decide⟩,⟨33642, by decide⟩,⟨33643, by decide⟩,⟨33644, by decide⟩,⟨33645, by decide⟩,⟨33646, by decide⟩,⟨33647, by decide⟩,⟨33648, by decide⟩]
def part1 : List (Fin 77381) := [⟨33649, by decide⟩,⟨33650, by decide⟩,⟨33651, by decide⟩,⟨33652, by decide⟩,⟨33653, by decide⟩,⟨33654, by decide⟩,⟨33655, by decide⟩,⟨33656, by decide⟩,⟨33657, by decide⟩,⟨33658, by decide⟩,⟨33659, by decide⟩,⟨33660, by decide⟩,⟨33661, by decide⟩,⟨33662, by decide⟩,⟨33663, by decide⟩,⟨33664, by decide⟩]
def part2 : List (Fin 77381) := [⟨33665, by decide⟩,⟨33666, by decide⟩,⟨33667, by decide⟩,⟨33668, by decide⟩,⟨33669, by decide⟩,⟨33670, by decide⟩,⟨33671, by decide⟩,⟨33672, by decide⟩,⟨33673, by decide⟩,⟨33674, by decide⟩,⟨33675, by decide⟩,⟨33676, by decide⟩,⟨33677, by decide⟩,⟨33678, by decide⟩,⟨33679, by decide⟩,⟨33680, by decide⟩]
def part3 : List (Fin 77381) := [⟨33681, by decide⟩,⟨33682, by decide⟩,⟨33683, by decide⟩,⟨33684, by decide⟩,⟨33685, by decide⟩,⟨33686, by decide⟩,⟨33687, by decide⟩,⟨33688, by decide⟩,⟨33689, by decide⟩,⟨33690, by decide⟩,⟨33691, by decide⟩,⟨33692, by decide⟩,⟨33693, by decide⟩,⟨33694, by decide⟩,⟨33695, by decide⟩,⟨33696, by decide⟩]
def part4 : List (Fin 77381) := [⟨33697, by decide⟩,⟨33698, by decide⟩,⟨33699, by decide⟩,⟨33700, by decide⟩,⟨33701, by decide⟩,⟨33702, by decide⟩,⟨33703, by decide⟩,⟨33704, by decide⟩,⟨33705, by decide⟩,⟨33706, by decide⟩,⟨33707, by decide⟩,⟨33708, by decide⟩,⟨33709, by decide⟩,⟨33710, by decide⟩,⟨33711, by decide⟩,⟨33712, by decide⟩]
def part5 : List (Fin 77381) := [⟨33713, by decide⟩,⟨33714, by decide⟩,⟨33715, by decide⟩,⟨33716, by decide⟩,⟨33717, by decide⟩,⟨33718, by decide⟩,⟨33719, by decide⟩,⟨33720, by decide⟩,⟨33721, by decide⟩,⟨33722, by decide⟩,⟨33723, by decide⟩,⟨33724, by decide⟩,⟨33725, by decide⟩,⟨33726, by decide⟩,⟨33727, by decide⟩,⟨33728, by decide⟩]
def part6 : List (Fin 77381) := [⟨33729, by decide⟩,⟨33730, by decide⟩,⟨33731, by decide⟩,⟨33732, by decide⟩,⟨33733, by decide⟩,⟨33734, by decide⟩,⟨33735, by decide⟩,⟨33736, by decide⟩,⟨33737, by decide⟩,⟨33738, by decide⟩,⟨33739, by decide⟩,⟨33740, by decide⟩,⟨33741, by decide⟩,⟨33742, by decide⟩,⟨33743, by decide⟩,⟨33744, by decide⟩]
def part7 : List (Fin 77381) := [⟨33745, by decide⟩,⟨33746, by decide⟩,⟨33747, by decide⟩,⟨33748, by decide⟩,⟨33749, by decide⟩,⟨33750, by decide⟩,⟨33751, by decide⟩,⟨33752, by decide⟩,⟨33753, by decide⟩,⟨33754, by decide⟩,⟨33755, by decide⟩,⟨33756, by decide⟩,⟨33757, by decide⟩,⟨33758, by decide⟩,⟨33759, by decide⟩,⟨33760, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33633 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33633 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33633
