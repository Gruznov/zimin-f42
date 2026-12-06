import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28649`: IDs 28649 … 28776

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28649 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28649
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28649, by decide⟩,⟨28650, by decide⟩,⟨28651, by decide⟩,⟨28652, by decide⟩,⟨28653, by decide⟩,⟨28654, by decide⟩,⟨28655, by decide⟩,⟨28656, by decide⟩,⟨28657, by decide⟩,⟨28658, by decide⟩,⟨28659, by decide⟩,⟨28660, by decide⟩,⟨28661, by decide⟩,⟨28662, by decide⟩,⟨28663, by decide⟩,⟨28664, by decide⟩]
def part1 : List (Fin 77381) := [⟨28665, by decide⟩,⟨28666, by decide⟩,⟨28667, by decide⟩,⟨28668, by decide⟩,⟨28669, by decide⟩,⟨28670, by decide⟩,⟨28671, by decide⟩,⟨28672, by decide⟩,⟨28673, by decide⟩,⟨28674, by decide⟩,⟨28675, by decide⟩,⟨28676, by decide⟩,⟨28677, by decide⟩,⟨28678, by decide⟩,⟨28679, by decide⟩,⟨28680, by decide⟩]
def part2 : List (Fin 77381) := [⟨28681, by decide⟩,⟨28682, by decide⟩,⟨28683, by decide⟩,⟨28684, by decide⟩,⟨28685, by decide⟩,⟨28686, by decide⟩,⟨28687, by decide⟩,⟨28688, by decide⟩,⟨28689, by decide⟩,⟨28690, by decide⟩,⟨28691, by decide⟩,⟨28692, by decide⟩,⟨28693, by decide⟩,⟨28694, by decide⟩,⟨28695, by decide⟩,⟨28696, by decide⟩]
def part3 : List (Fin 77381) := [⟨28697, by decide⟩,⟨28698, by decide⟩,⟨28699, by decide⟩,⟨28700, by decide⟩,⟨28701, by decide⟩,⟨28702, by decide⟩,⟨28703, by decide⟩,⟨28704, by decide⟩,⟨28705, by decide⟩,⟨28706, by decide⟩,⟨28707, by decide⟩,⟨28708, by decide⟩,⟨28709, by decide⟩,⟨28710, by decide⟩,⟨28711, by decide⟩,⟨28712, by decide⟩]
def part4 : List (Fin 77381) := [⟨28713, by decide⟩,⟨28714, by decide⟩,⟨28715, by decide⟩,⟨28716, by decide⟩,⟨28717, by decide⟩,⟨28718, by decide⟩,⟨28719, by decide⟩,⟨28720, by decide⟩,⟨28721, by decide⟩,⟨28722, by decide⟩,⟨28723, by decide⟩,⟨28724, by decide⟩,⟨28725, by decide⟩,⟨28726, by decide⟩,⟨28727, by decide⟩,⟨28728, by decide⟩]
def part5 : List (Fin 77381) := [⟨28729, by decide⟩,⟨28730, by decide⟩,⟨28731, by decide⟩,⟨28732, by decide⟩,⟨28733, by decide⟩,⟨28734, by decide⟩,⟨28735, by decide⟩,⟨28736, by decide⟩,⟨28737, by decide⟩,⟨28738, by decide⟩,⟨28739, by decide⟩,⟨28740, by decide⟩,⟨28741, by decide⟩,⟨28742, by decide⟩,⟨28743, by decide⟩,⟨28744, by decide⟩]
def part6 : List (Fin 77381) := [⟨28745, by decide⟩,⟨28746, by decide⟩,⟨28747, by decide⟩,⟨28748, by decide⟩,⟨28749, by decide⟩,⟨28750, by decide⟩,⟨28751, by decide⟩,⟨28752, by decide⟩,⟨28753, by decide⟩,⟨28754, by decide⟩,⟨28755, by decide⟩,⟨28756, by decide⟩,⟨28757, by decide⟩,⟨28758, by decide⟩,⟨28759, by decide⟩,⟨28760, by decide⟩]
def part7 : List (Fin 77381) := [⟨28761, by decide⟩,⟨28762, by decide⟩,⟨28763, by decide⟩,⟨28764, by decide⟩,⟨28765, by decide⟩,⟨28766, by decide⟩,⟨28767, by decide⟩,⟨28768, by decide⟩,⟨28769, by decide⟩,⟨28770, by decide⟩,⟨28771, by decide⟩,⟨28772, by decide⟩,⟨28773, by decide⟩,⟨28774, by decide⟩,⟨28775, by decide⟩,⟨28776, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28649 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28649 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28649
