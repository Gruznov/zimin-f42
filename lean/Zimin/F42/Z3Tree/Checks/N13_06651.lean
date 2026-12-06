import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_06651`: IDs 6651 … 6702

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6651 52`, proved in 4 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_06651
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6651, by decide⟩,⟨6652, by decide⟩,⟨6653, by decide⟩,⟨6654, by decide⟩,⟨6655, by decide⟩,⟨6656, by decide⟩,⟨6657, by decide⟩,⟨6658, by decide⟩,⟨6659, by decide⟩,⟨6660, by decide⟩,⟨6661, by decide⟩,⟨6662, by decide⟩,⟨6663, by decide⟩,⟨6664, by decide⟩,⟨6665, by decide⟩,⟨6666, by decide⟩]
def part1 : List (Fin 77381) := [⟨6667, by decide⟩,⟨6668, by decide⟩,⟨6669, by decide⟩,⟨6670, by decide⟩,⟨6671, by decide⟩,⟨6672, by decide⟩,⟨6673, by decide⟩,⟨6674, by decide⟩,⟨6675, by decide⟩,⟨6676, by decide⟩,⟨6677, by decide⟩,⟨6678, by decide⟩,⟨6679, by decide⟩,⟨6680, by decide⟩,⟨6681, by decide⟩,⟨6682, by decide⟩]
def part2 : List (Fin 77381) := [⟨6683, by decide⟩,⟨6684, by decide⟩,⟨6685, by decide⟩,⟨6686, by decide⟩,⟨6687, by decide⟩,⟨6688, by decide⟩,⟨6689, by decide⟩,⟨6690, by decide⟩,⟨6691, by decide⟩,⟨6692, by decide⟩,⟨6693, by decide⟩,⟨6694, by decide⟩,⟨6695, by decide⟩,⟨6696, by decide⟩,⟨6697, by decide⟩,⟨6698, by decide⟩]
def part3 : List (Fin 77381) := [⟨6699, by decide⟩,⟨6700, by decide⟩,⟨6701, by decide⟩,⟨6702, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ ([]))))
theorem parts_exact : allParts = blockIds 6651 52 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6651 52) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ ([]))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ ([])))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ ([]))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 ([])).mpr ⟨part3_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_06651
