import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_54739`: IDs 54739 … 54810

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54739 72`, proved in 5 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_54739
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54739, by decide⟩,⟨54740, by decide⟩,⟨54741, by decide⟩,⟨54742, by decide⟩,⟨54743, by decide⟩,⟨54744, by decide⟩,⟨54745, by decide⟩,⟨54746, by decide⟩,⟨54747, by decide⟩,⟨54748, by decide⟩,⟨54749, by decide⟩,⟨54750, by decide⟩,⟨54751, by decide⟩,⟨54752, by decide⟩,⟨54753, by decide⟩,⟨54754, by decide⟩]
def part1 : List (Fin 77381) := [⟨54755, by decide⟩,⟨54756, by decide⟩,⟨54757, by decide⟩,⟨54758, by decide⟩,⟨54759, by decide⟩,⟨54760, by decide⟩,⟨54761, by decide⟩,⟨54762, by decide⟩,⟨54763, by decide⟩,⟨54764, by decide⟩,⟨54765, by decide⟩,⟨54766, by decide⟩,⟨54767, by decide⟩,⟨54768, by decide⟩,⟨54769, by decide⟩,⟨54770, by decide⟩]
def part2 : List (Fin 77381) := [⟨54771, by decide⟩,⟨54772, by decide⟩,⟨54773, by decide⟩,⟨54774, by decide⟩,⟨54775, by decide⟩,⟨54776, by decide⟩,⟨54777, by decide⟩,⟨54778, by decide⟩,⟨54779, by decide⟩,⟨54780, by decide⟩,⟨54781, by decide⟩,⟨54782, by decide⟩,⟨54783, by decide⟩,⟨54784, by decide⟩,⟨54785, by decide⟩,⟨54786, by decide⟩]
def part3 : List (Fin 77381) := [⟨54787, by decide⟩,⟨54788, by decide⟩,⟨54789, by decide⟩,⟨54790, by decide⟩,⟨54791, by decide⟩,⟨54792, by decide⟩,⟨54793, by decide⟩,⟨54794, by decide⟩,⟨54795, by decide⟩,⟨54796, by decide⟩,⟨54797, by decide⟩,⟨54798, by decide⟩,⟨54799, by decide⟩,⟨54800, by decide⟩,⟨54801, by decide⟩,⟨54802, by decide⟩]
def part4 : List (Fin 77381) := [⟨54803, by decide⟩,⟨54804, by decide⟩,⟨54805, by decide⟩,⟨54806, by decide⟩,⟨54807, by decide⟩,⟨54808, by decide⟩,⟨54809, by decide⟩,⟨54810, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ ([])))))
theorem parts_exact : allParts = blockIds 54739 72 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54739 72) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ ([])))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ ([]))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ ([])))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ ([]))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 ([])).mpr ⟨part4_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_54739
