import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27625`: IDs 27625 … 27752

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27625 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27625
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27625, by decide⟩,⟨27626, by decide⟩,⟨27627, by decide⟩,⟨27628, by decide⟩,⟨27629, by decide⟩,⟨27630, by decide⟩,⟨27631, by decide⟩,⟨27632, by decide⟩,⟨27633, by decide⟩,⟨27634, by decide⟩,⟨27635, by decide⟩,⟨27636, by decide⟩,⟨27637, by decide⟩,⟨27638, by decide⟩,⟨27639, by decide⟩,⟨27640, by decide⟩]
def part1 : List (Fin 77381) := [⟨27641, by decide⟩,⟨27642, by decide⟩,⟨27643, by decide⟩,⟨27644, by decide⟩,⟨27645, by decide⟩,⟨27646, by decide⟩,⟨27647, by decide⟩,⟨27648, by decide⟩,⟨27649, by decide⟩,⟨27650, by decide⟩,⟨27651, by decide⟩,⟨27652, by decide⟩,⟨27653, by decide⟩,⟨27654, by decide⟩,⟨27655, by decide⟩,⟨27656, by decide⟩]
def part2 : List (Fin 77381) := [⟨27657, by decide⟩,⟨27658, by decide⟩,⟨27659, by decide⟩,⟨27660, by decide⟩,⟨27661, by decide⟩,⟨27662, by decide⟩,⟨27663, by decide⟩,⟨27664, by decide⟩,⟨27665, by decide⟩,⟨27666, by decide⟩,⟨27667, by decide⟩,⟨27668, by decide⟩,⟨27669, by decide⟩,⟨27670, by decide⟩,⟨27671, by decide⟩,⟨27672, by decide⟩]
def part3 : List (Fin 77381) := [⟨27673, by decide⟩,⟨27674, by decide⟩,⟨27675, by decide⟩,⟨27676, by decide⟩,⟨27677, by decide⟩,⟨27678, by decide⟩,⟨27679, by decide⟩,⟨27680, by decide⟩,⟨27681, by decide⟩,⟨27682, by decide⟩,⟨27683, by decide⟩,⟨27684, by decide⟩,⟨27685, by decide⟩,⟨27686, by decide⟩,⟨27687, by decide⟩,⟨27688, by decide⟩]
def part4 : List (Fin 77381) := [⟨27689, by decide⟩,⟨27690, by decide⟩,⟨27691, by decide⟩,⟨27692, by decide⟩,⟨27693, by decide⟩,⟨27694, by decide⟩,⟨27695, by decide⟩,⟨27696, by decide⟩,⟨27697, by decide⟩,⟨27698, by decide⟩,⟨27699, by decide⟩,⟨27700, by decide⟩,⟨27701, by decide⟩,⟨27702, by decide⟩,⟨27703, by decide⟩,⟨27704, by decide⟩]
def part5 : List (Fin 77381) := [⟨27705, by decide⟩,⟨27706, by decide⟩,⟨27707, by decide⟩,⟨27708, by decide⟩,⟨27709, by decide⟩,⟨27710, by decide⟩,⟨27711, by decide⟩,⟨27712, by decide⟩,⟨27713, by decide⟩,⟨27714, by decide⟩,⟨27715, by decide⟩,⟨27716, by decide⟩,⟨27717, by decide⟩,⟨27718, by decide⟩,⟨27719, by decide⟩,⟨27720, by decide⟩]
def part6 : List (Fin 77381) := [⟨27721, by decide⟩,⟨27722, by decide⟩,⟨27723, by decide⟩,⟨27724, by decide⟩,⟨27725, by decide⟩,⟨27726, by decide⟩,⟨27727, by decide⟩,⟨27728, by decide⟩,⟨27729, by decide⟩,⟨27730, by decide⟩,⟨27731, by decide⟩,⟨27732, by decide⟩,⟨27733, by decide⟩,⟨27734, by decide⟩,⟨27735, by decide⟩,⟨27736, by decide⟩]
def part7 : List (Fin 77381) := [⟨27737, by decide⟩,⟨27738, by decide⟩,⟨27739, by decide⟩,⟨27740, by decide⟩,⟨27741, by decide⟩,⟨27742, by decide⟩,⟨27743, by decide⟩,⟨27744, by decide⟩,⟨27745, by decide⟩,⟨27746, by decide⟩,⟨27747, by decide⟩,⟨27748, by decide⟩,⟨27749, by decide⟩,⟨27750, by decide⟩,⟨27751, by decide⟩,⟨27752, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27625 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27625 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27625
